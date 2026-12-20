import HoTTLean.Typechecker.Equate
import HoTTLean.Frontend.Checked

/-! ## Typechecker

This module contains the top-level typechecker implementation.

For now it is specialized to axioms named by `Lean.Name`. -/

namespace SynthLean
open Qq

def traceClsTypechecker : Lean.Name := `SynthLean.Typechecker

initialize
  Lean.registerTraceClass traceClsTypechecker

partial def lookupVar (vΓ : Q(TpEnv Lean.Name)) (i : Q(Nat)) :
    Lean.MetaM ((vA : Q(Val Lean.Name)) × (l : Q(Nat)) ×
      Q(∀ {E Γ}, TpEnvEqCtx E $vΓ Γ → ∃ A,
        ValEqTp E Γ $l $vA A ∧ Lookup Γ $i A $l)) :=
  match i, vΓ with
  | _, ~q([]) => throwError "bvar {i} out of range in type environment{Lean.indentExpr vΓ}"
  | ~q(.zero), ~q(($vA, $l) :: _) => do
    return ⟨q($vA), q($l), q(by as_aux_lemma =>
      introv vΓ
      simp +zetaDelta only at vΓ
      rcases vΓ with _ | ⟨vΓ, vA⟩
      exact ⟨_, vA.wk vA.wf_tp, Lookup.zero ..⟩
    )⟩
  | ~q($i' + 1), ~q(_ :: $vΓ') => do
    let ⟨vA, l, pf⟩ ← lookupVar q($vΓ') q($i')
    return ⟨q($vA), q($l), q(by as_aux_lemma =>
      introv vΓ
      simp +zetaDelta only at vΓ ⊢
      rcases vΓ with _ | ⟨vΓ', vB⟩
      have ⟨_, vA, lk⟩ := $pf vΓ'
      exact ⟨_, vA.wk vB.wf_tp, lk.succ ..⟩
    )⟩

/-- Encode a polymorphic axiom base name and its universe level arguments injectively
using `Lean.Name.mkNum`. For monomorphic axioms (`ls = []`), returns `base` unchanged. -/
def polyAxName (base : Lean.Name) (ls : List Nat) : Lean.Name :=
  ls.foldl Lean.Name.mkNum base

private partial def decomposePolyNameGo (cur : Lean.Expr) (acc : List Q(Nat)) :
    Lean.MetaM (Option (Lean.Name × List Q(Nat))) := do
  if cur.isAppOfArity ``Lean.Name.mkNum 2 then
    let args := cur.getAppArgs
    decomposePolyNameGo args[0]! (args[1]! :: acc)
  else if cur.isAppOfArity ``Lean.Name.num 2 then
    let args := cur.getAppArgs
    decomposePolyNameGo args[0]! (args[1]! :: acc)
  else if acc.isEmpty then
    return none
  else
    try
      let base ← unsafe Lean.Meta.evalExpr Lean.Name (q(Lean.Name)) cur
      return some (base, acc)
    catch _ =>
      return none

private def decomposePolyName (e : Q(Lean.Name)) :
    Lean.MetaM (Option (Lean.Name × List Q(Nat))) :=
  decomposePolyNameGo e []

/-- Reduce a `CheckedAx` or `CheckedDef` projection (`name`, `l`, `tp`, `nfTp`) directly from
its constructor without unfolding symbolic `max`, `+ 1`, or `Expr` subterms. -/
def reduceAxProj? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let spec? : Option (Lean.Name × Nat) :=
    if args.size != 3 then none
    else if fn.isConstOf ``CheckedAx.name then some (``CheckedAx.mk, 2)
    else if fn.isConstOf ``CheckedAx.l then some (``CheckedAx.mk, 4)
    else if fn.isConstOf ``CheckedAx.tp then some (``CheckedAx.mk, 5)
    else if fn.isConstOf ``CheckedAx.nfTp then some (``CheckedAx.mk, 6)
    else if fn.isConstOf ``CheckedDef.l then some (``CheckedDef.mk, 2)
    else if fn.isConstOf ``CheckedDef.tp then some (``CheckedDef.mk, 3)
    else if fn.isConstOf ``CheckedDef.nfTp then some (``CheckedDef.mk, 4)
    else none
  let some (ctorName, fieldIdx) := spec? | return none
  let some s ← Lean.Meta.unfoldDefinition? args[2]! | return none
  let s ← Lean.Meta.whnfCore s
  if s.isAppOfArity ctorName 8 then
    return some s.getAppArgs[fieldIdx]!
  return none

private def reduceNameProj (c : Q(Lean.Name)) : Lean.MetaM Q(Lean.Name) := do
  match ← reduceAxProj? c with
  | some c' => return c'
  | none => return c

/-- Prove `(proj obj₁) = (proj obj₂)` for a `CheckedAx` / `CheckedDef` projection
(e.g. `CheckedAx.val`, `CheckedDef.val`) whose objects share the same head and differ
only in `Nat` arguments provably equal via `proveNat`, without unfolding bodies or `Nat.max`. -/
private def proveNatArgProjCongr? (lhs rhs : Lean.Expr)
    (proveNat : (a b : Q(Nat)) → Lean.MetaM (Option Q($a = $b))) :
    Lean.MetaM (Option Lean.Expr) := do
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  let fnL := lhs.getAppFn
  let fnR := rhs.getAppFn
  if fnL != fnR then return none
  let isProj :=
    fnL.isConstOf ``CheckedAx.val || fnL.isConstOf ``CheckedDef.val ||
    fnL.isConstOf ``CheckedAx.tp || fnL.isConstOf ``CheckedDef.tp ||
    fnL.isConstOf ``CheckedAx.name || fnL.isConstOf ``CheckedDef.l ||
    fnL.isConstOf ``CheckedAx.l
  if !isProj then return none
  let argsL := lhs.getAppArgs
  let argsR := rhs.getAppArgs
  if argsL.size != 3 || argsR.size != 3 then return none
  let sameChi := argsL[0]! == argsR[0]! ||
    (← Lean.Meta.withReducible (Lean.Meta.isDefEq argsL[0]! argsR[0]!))
  if !sameChi then return none
  let objL := argsL[2]!.consumeMData
  let objR := argsR[2]!.consumeMData
  let objFnL := objL.getAppFn
  let objFnR := objR.getAppFn
  let oArgsL := objL.getAppArgs
  let oArgsR := objR.getAppArgs
  if objFnL != objFnR || oArgsL.size != oArgsR.size || oArgsL.size == 0 then
    return none
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  let restore : Lean.MetaM (Option Lean.Expr) := do
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return none
  try
    let mut diffIdxs : Array Nat := #[]
    let mut diffPfs : Array Lean.Expr := #[]
    for i in [:oArgsL.size] do
      let a := oArgsL[i]!
      let b := oArgsR[i]!
      if a == b then continue
      let aTy ← Lean.Meta.inferType a
      let bTy ← Lean.Meta.inferType b
      let aIsNat := aTy.isConstOf ``Nat ||
        (← Lean.Meta.withReducible (Lean.Meta.isDefEq aTy q(Nat)))
      let bIsNat := bTy.isConstOf ``Nat ||
        (← Lean.Meta.withReducible (Lean.Meta.isDefEq bTy q(Nat)))
      if !aIsNat || !bIsNat then return ← restore
      let some hp ← proveNat a b | return ← restore
      if hp.hasSorry || hp.hasMVar then return ← restore
      diffIdxs := diffIdxs.push i
      diffPfs := diffPfs.push hp
    if diffIdxs.isEmpty then
      if ← Lean.Meta.withReducible (Lean.Meta.isDefEq lhs rhs) then
        return some (← Lean.Meta.mkEqRefl lhs)
      return ← restore
    let decls : Array (Lean.Name × (Array Lean.Expr → Lean.MetaM Lean.Expr)) :=
      diffIdxs.map fun i => (Lean.Name.mkSimple s!"_u{i}", fun _ => pure q(Nat))
    let pf? ← Lean.Meta.withLocalDeclsD decls fun uVars => do
      let mut oArgsVar := oArgsL
      for j in [:diffIdxs.size] do
        oArgsVar := oArgsVar.set! diffIdxs[j]! uVars[j]!
      let objVar := Lean.mkAppN objFnL oArgsVar
      let objVarTy ← Lean.Meta.withReducible (Lean.Meta.whnf (← Lean.Meta.inferType objVar))
      if !(objVarTy.isAppOfArity ``CheckedAx 2 || objVarTy.isAppOfArity ``CheckedDef 2) then
        return none
      let eVar := objVarTy.getAppArgs[1]!
      let body := Lean.mkAppN fnL #[argsL[0]!, eVar, objVar]
      let bodyTy ← Lean.Meta.inferType body
      if uVars.any (fun u => bodyTy.containsFVar u.fvarId!) then
        return none
      let lam ← Lean.Meta.mkLambdaFVars uVars body
      let mut h : Lean.Expr ← Lean.Meta.mkCongrArg lam diffPfs[0]!
      for j in [1:diffIdxs.size] do
        h ← Lean.Meta.mkCongr h diffPfs[j]!
      return some h
    let some h := pf? | return ← restore
    if h.hasSorry || h.hasMVar then return ← restore
    let hTy ← Lean.Meta.inferType h
    let some (_, hL, hR) := hTy.eq? | return ← restore
    if !(← Lean.Meta.withReducible (Lean.Meta.isDefEq hL lhs)) then return ← restore
    if !(← Lean.Meta.withReducible (Lean.Meta.isDefEq hR rhs)) then return ← restore
    return some h
  catch _ =>
    return ← restore

/-- Prove `c' = c` structurally without unfolding `Nat.max`. -/
private partial def proveNameEq? (c' c : Q(Lean.Name)) :
    Lean.MetaM (Option Q($c' = $c)) := do
  let c'r ← reduceNameProj c'
  let cr ← reduceNameProj c
  have : $c'r =Q $c' := .unsafeIntro
  have : $cr =Q $c := .unsafeIntro
  if c'r == cr then
    return some (← Lean.Meta.mkEqRefl c'r)
  if ← Lean.Meta.withReducible (Lean.Meta.isDefEq c'r cr) then
    return some (← Lean.Meta.mkEqRefl c'r)
  if (c'r.isAppOfArity ``Lean.Name.mkNum 2 || c'r.isAppOfArity ``Lean.Name.num 2) &&
      (cr.isAppOfArity ``Lean.Name.mkNum 2 || cr.isAppOfArity ``Lean.Name.num 2) then
    let a' := c'r.getAppArgs
    let a := cr.getAppArgs
    have p' : Q(Lean.Name) := a'[0]!
    have n' : Q(Nat) := a'[1]!
    have p : Q(Lean.Name) := a[0]!
    have n : Q(Nat) := a[1]!
    if let some hp ← proveNameEq? p' p then
      if let some hn ← proveNatEq? n' n then
        have : $c'r =Q Lean.Name.num $p' $n' := .unsafeIntro
        have : $cr =Q Lean.Name.num $p $n := .unsafeIntro
        return some q(congrArg₂ Lean.Name.num $hp $hn)
    return none
  if let some h ← proveNatArgProjCongr? c'r cr proveNatEq? then
    return some h
  if !(hasMaxNode c'r || hasMaxNode cr) then
    if ← Lean.Meta.isDefEq c'r cr then
      return some (← Lean.Meta.mkEqRefl c'r)
  return none

/-- Prove `A' = A` structurally on `Expr Lean.Name` without unfolding `Nat.max`. -/
private partial def proveExprEq? (A' A : Q(Expr Lean.Name)) :
    Lean.MetaM (Option Q($A' = $A)) := do
  let A'r : Q(Expr Lean.Name) := match ← reduceAxProj? A' with | some x => x | none => A'
  let Ar : Q(Expr Lean.Name) := match ← reduceAxProj? A with | some x => x | none => A
  have : $A'r =Q $A' := .unsafeIntro
  have : $Ar =Q $A := .unsafeIntro
  if A'r == Ar then
    return some (← Lean.Meta.mkEqRefl A'r)
  if ← Lean.Meta.withReducible (Lean.Meta.isDefEq A'r Ar) then
    return some (← Lean.Meta.mkEqRefl A'r)
  match A'r, Ar with
  | ~q(.univ $n'), ~q(.univ $n) =>
    if let some hn ← proveNatEq? n' n then
      return some q(congrArg Expr.univ $hn)
    return none
  | ~q(.bvar $i'), ~q(.bvar $i) =>
    if let some hi ← proveNatEq? i' i then
      return some q(congrArg Expr.bvar $hi)
    return none
  | ~q(.ax $c' $T'), ~q(.ax $c $T) =>
    if let some hc ← proveNameEq? c' c then
      if let some hT ← proveExprEq? T' T then
        return some q(congrArg₂ Expr.ax $hc $hT)
    return none
  | ~q(.pi $A₁ $B₁), ~q(.pi $A₂ $B₂) =>
    if let some hA ← proveExprEq? A₁ A₂ then
      if let some hB ← proveExprEq? B₁ B₂ then
        return some q(congrArg₂ Expr.pi $hA $hB)
    return none
  | ~q(.sigma $A₁ $B₁), ~q(.sigma $A₂ $B₂) =>
    if let some hA ← proveExprEq? A₁ A₂ then
      if let some hB ← proveExprEq? B₁ B₂ then
        return some q(congrArg₂ Expr.sigma $hA $hB)
    return none
  | ~q(.Id $A₁ $a₁ $b₁), ~q(.Id $A₂ $a₂ $b₂) =>
    if let some hA ← proveExprEq? A₁ A₂ then
      if let some ha ← proveExprEq? a₁ a₂ then
        if let some hb ← proveExprEq? b₁ b₂ then
          return some q(congr (congrArg₂ Expr.Id $hA $ha) $hb)
    return none
  | ~q(.lam $A₁ $b₁), ~q(.lam $A₂ $b₂) =>
    if let some hA ← proveExprEq? A₁ A₂ then
      if let some hb ← proveExprEq? b₁ b₂ then
        return some q(congrArg₂ Expr.lam $hA $hb)
    return none
  | ~q(.app $B₁ $f₁ $a₁), ~q(.app $B₂ $f₂ $a₂) =>
    if let some hB ← proveExprEq? B₁ B₂ then
      if let some hf ← proveExprEq? f₁ f₂ then
        if let some ha ← proveExprEq? a₁ a₂ then
          return some q(congr (congrArg₂ Expr.app $hB $hf) $ha)
    return none
  | ~q(.pair $B₁ $f₁ $s₁), ~q(.pair $B₂ $f₂ $s₂) =>
    if let some hB ← proveExprEq? B₁ B₂ then
      if let some hf ← proveExprEq? f₁ f₂ then
        if let some hs ← proveExprEq? s₁ s₂ then
          return some q(congr (congrArg₂ Expr.pair $hB $hf) $hs)
    return none
  | ~q(.fst $A₁ $B₁ $p₁), ~q(.fst $A₂ $B₂ $p₂) =>
    if let some hA ← proveExprEq? A₁ A₂ then
      if let some hB ← proveExprEq? B₁ B₂ then
        if let some hp ← proveExprEq? p₁ p₂ then
          return some q(congr (congrArg₂ Expr.fst $hA $hB) $hp)
    return none
  | ~q(.snd $A₁ $B₁ $p₁), ~q(.snd $A₂ $B₂ $p₂) =>
    if let some hA ← proveExprEq? A₁ A₂ then
      if let some hB ← proveExprEq? B₁ B₂ then
        if let some hp ← proveExprEq? p₁ p₂ then
          return some q(congr (congrArg₂ Expr.snd $hA $hB) $hp)
    return none
  | ~q(.refl $a₁), ~q(.refl $a₂) =>
    if let some ha ← proveExprEq? a₁ a₂ then
      return some q(congrArg Expr.refl $ha)
    return none
  | ~q(.idRec $a₁ $M₁ $r₁ $b₁ $h₁), ~q(.idRec $a₂ $M₂ $r₂ $b₂ $h₂) =>
    if let some ha ← proveExprEq? a₁ a₂ then
      if let some hM ← proveExprEq? M₁ M₂ then
        if let some hr ← proveExprEq? r₁ r₂ then
          if let some hb ← proveExprEq? b₁ b₂ then
            if let some hh ← proveExprEq? h₁ h₂ then
              return some q(congr (congr (congr (congrArg₂ Expr.idRec $ha $hM) $hr) $hb) $hh)
    return none
  | ~q(.el $a₁), ~q(.el $a₂) =>
    if let some ha ← proveExprEq? a₁ a₂ then
      return some q(congrArg Expr.el $ha)
    return none
  | ~q(.code $A₁), ~q(.code $A₂) =>
    if let some hA ← proveExprEq? A₁ A₂ then
      return some q(congrArg Expr.code $hA)
    return none
  | _, _ =>
    if let some h ← proveNatArgProjCongr? A'r Ar proveNatEq? then
      return some h
    if A'r.isAppOfArity ``CheckedAx.val 3 && Ar.isAppOfArity ``Expr.ax 3 then
      let args := A'r.getAppArgs
      let A'u : Q(Expr Lean.Name) := Lean.mkAppN (.const ``Expr.ax [])
        #[args[0]!, Lean.mkAppN (.const ``CheckedAx.name []) args,
          Lean.mkAppN (.const ``CheckedAx.tp []) args]
      have : $A'u =Q $A'r := .unsafeIntro
      return ← proveExprEq? A'u Ar
    if A'r.isAppOfArity ``Expr.ax 3 && Ar.isAppOfArity ``CheckedAx.val 3 then
      let args := Ar.getAppArgs
      let Au : Q(Expr Lean.Name) := Lean.mkAppN (.const ``Expr.ax [])
        #[args[0]!, Lean.mkAppN (.const ``CheckedAx.name []) args,
          Lean.mkAppN (.const ``CheckedAx.tp []) args]
      have : $Au =Q $Ar := .unsafeIntro
      return ← proveExprEq? A'r Au
    if !(hasMaxNode A'r || hasMaxNode Ar) then
      if ← Lean.Meta.isDefEq A'r Ar then
        return some (← Lean.Meta.mkEqRefl A'r)
    return none

private def proveNameNe (c' c : Q(Lean.Name)) : Lean.MetaM (Option Q($c' ≠ $c)) := do
  let c'r ← reduceNameProj c'
  let cr ← reduceNameProj c
  have : $c'r =Q $c' := .unsafeIntro
  have : $cr =Q $c := .unsafeIntro
  -- Concrete fast path via `decide`.
  if !c'r.hasFVar && !cr.hasFVar then
    let b : Q(Bool) ← Lean.Meta.whnf q(decide ($c'r = $cr))
    if ← Lean.Meta.isDefEq b q(false) then
      let pf : Q(decide ($c'r = $cr) = false) ← Lean.Meta.mkEqRefl q(decide ($c'r = $cr))
      return some q(decide_eq_false_iff_not.mp $pf)
  -- Structural comparison for `mkNum` / `num` names.
  let d' ← decomposePolyName c'r
  let d ← decomposePolyName cr
  match d', d with
  | some (b', ls'), some (b, ls) =>
    if b' == b && ls'.length == ls.length then
      -- Try proving at least one numeric component differs via `omega`.
      let rec findNe (i : Nat) (xs ys : List Q(Nat)) :
          Lean.MetaM (Option (Nat × Lean.Expr)) := do
        match xs, ys with
        | x :: xs', y :: ys' =>
          if x == y || (← proveNatEq? x y).isSome then
            findNe (i + 1) xs' ys'
          else if countMaxNodes x + countMaxNodes y ≤ 3 then
            try
              let pf ← proveByOmega q($x ≠ $y)
              return some (i, pf)
            catch _ =>
              findNe (i + 1) xs' ys'
          else
            findNe (i + 1) xs' ys'
        | _, _ => return none
      if let some (_, hne) ← findNe 0 ls' ls then
        try
          let mvar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar q($c'r ≠ $cr)
          let goals ← runTacticInMeta mvar.mvarId! do
            Lean.Elab.Tactic.evalTactic (← `(tactic| intro h))
            Lean.Elab.Tactic.evalTactic (← `(tactic|
              simp only [Lean.Name.mkNum, Lean.Name.num.injEq, true_and, and_true] at h))
            let hneStx ← Lean.Elab.Term.exprToSyntax hne
            Lean.Elab.Tactic.evalTactic (← `(tactic|
              first
              | exact $hneStx h
              | exact $hneStx (by simp_all)
              | contradiction))
          if goals.isEmpty then
            let pf ← Lean.instantiateMVars mvar
            if !pf.hasSorry && !pf.hasMVar then
              return some pf
        catch _ => pure ()
      return none
    else
      -- Different base or arity: `simp [Name.mkNum]` proves inequality.
      try
        let mvar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar q($c'r ≠ $cr)
        let goals ← runTacticInMeta mvar.mvarId! do
          Lean.Elab.Tactic.evalTactic (← `(tactic| simp [Lean.Name.mkNum]))
        if goals.isEmpty then
          let pf ← Lean.instantiateMVars mvar
          if !pf.hasSorry && !pf.hasMVar then
            return some pf
      catch _ => pure ()
      return none
  | some _, none | none, some _ =>
    if !cr.hasFVar || !c'r.hasFVar then
      try
        let mvar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar q($c'r ≠ $cr)
        let goals ← runTacticInMeta mvar.mvarId! do
          Lean.Elab.Tactic.evalTactic (← `(tactic| simp [Lean.Name.mkNum]))
        if goals.isEmpty then
          let pf ← Lean.instantiateMVars mvar
          if !pf.hasSorry && !pf.hasMVar then
            return some pf
      catch _ => pure ()
    return none
  | none, none => return none

/-- Recursively split conjunction hypotheses and eliminate fvar equalities by `subst`,
avoiding `simp_all` loops on swapped equalities like `u = v ∧ v = u`. -/
private partial def eliminateEqHyps (mvarId : Lean.MVarId) : Lean.MetaM (Option Lean.MVarId) := do
  mvarId.withContext do
    let lctx ← Lean.getLCtx
    -- First split any `And` hypotheses.
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if (← Lean.Meta.whnf decl.type).isAppOfArity ``And 2 then
        let subgoals ← mvarId.cases decl.fvarId
        if let #[sg] := subgoals then
          return ← eliminateEqHyps sg.mvarId
        return none
    -- Next eliminate any `x = y` where one side is an fvar not occurring in the other.
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← Lean.instantiateMVars decl.type
      if let some (_, lhs, rhs) := ty.eq? then
        let lhs ← Lean.instantiateMVars lhs
        let rhs ← Lean.instantiateMVars rhs
        if lhs.isFVar && rhs.isFVar && lhs == rhs then continue
        if lhs.isFVar && !(rhs.containsFVar lhs.fvarId!) then
          let mvarId' ← Lean.Meta.subst mvarId decl.fvarId
          return ← eliminateEqHyps mvarId'
        if rhs.isFVar && !(lhs.containsFVar rhs.fvarId!) then
          let mvarId' ← Lean.Meta.subst mvarId decl.fvarId
          return ← eliminateEqHyps mvarId'
    return some mvarId

/-- Count `max` nodes in `ty` and all non-implementation-detail local hypotheses. -/
private def ctxMaxNodes (ty : Lean.Expr) : Lean.MetaM Nat := do
  let mut n := countMaxNodes ty
  for decl in ← Lean.getLCtx do
    if decl.isImplementationDetail then continue
    n := n + countMaxNodes decl.type
  return n

/-- Close `mvarId` using a local hypothesis (directly or via `symm`) without unfolding
`Nat.max`. -/
private def tryAssumptionNoUnfold (mvarId : Lean.MVarId) (ty : Lean.Expr) :
    Lean.MetaM Bool := do
  let lctx ← Lean.getLCtx
  let eqInfo := ty.eq?
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty := (← Lean.instantiateMVars decl.type).consumeMData
    if dty == ty || (← Lean.Meta.withReducible (Lean.Meta.isDefEq dty ty)) then
      mvarId.assign decl.toExpr
      return true
    if let some (eqTy, lhs, rhs) := eqInfo then
      if let some (dEqTy, dLhs, dRhs) := dty.eq? then
        let sameTy := dEqTy == eqTy || (← Lean.Meta.withReducible (Lean.Meta.isDefEq dEqTy eqTy))
        if sameTy then
          let matchSymm :=
            (dLhs == rhs || (← Lean.Meta.withReducible (Lean.Meta.isDefEq dLhs rhs))) &&
            (dRhs == lhs || (← Lean.Meta.withReducible (Lean.Meta.isDefEq dRhs lhs)))
          if matchSymm then
            let pf ← Lean.Meta.mkEqSymm decl.toExpr
            mvarId.assign pf
            return true
  return false

private structure NatEqRule where
  src : Lean.Expr
  tgt : Lean.Expr
  pf : Lean.Expr
  deriving Inhabited

private def synthNatExpr : Lean.Expr := q(Nat)
private def synthNatMaxInst : Lean.Expr := (q(max (0 : Nat) 0) : Lean.Expr).getAppArgs[1]!
private def synthNatHAddInst : Lean.Expr := (q((0 : Nat) + 0) : Lean.Expr).getAppArgs[3]!

/-- Fast structural check for binary `Nat` congruence heads without invoking `isDefEq`. -/
private def isNatBinPure (e : Lean.Expr) : Bool :=
  if e.isAppOfArity ``Max.max 4 then
    let args := e.getAppArgs
    args[0]! == synthNatExpr && args[1]! == synthNatMaxInst
  else if e.isAppOfArity ``Nat.max 2 then
    true
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    let args := e.getAppArgs
    args[0]! == synthNatExpr && args[1]! == synthNatExpr &&
      args[2]! == synthNatExpr && args[3]! == synthNatHAddInst
  else if e.isAppOfArity ``Nat.add 2 then
    true
  else
    false

/-- Check whether `e` is a binary `Nat` operation (`max`, `Nat.max`, `+`, `Nat.add`),
falling back to reducible `Nat` type checks if typeclass instances differ syntactically. -/
private def isNatBin (e : Lean.Expr) : Lean.MetaM Bool := do
  if isNatBinPure e then return true
  if e.isAppOfArity ``Max.max 4 then
    let args := e.getAppArgs
    return args[0]!.isConstOf ``Nat ||
      (← Lean.Meta.withReducible (Lean.Meta.isDefEq args[0]! synthNatExpr))
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let args := e.getAppArgs
    let isN (t : Lean.Expr) : Lean.MetaM Bool :=
      pure (t.isConstOf ``Nat) <||> Lean.Meta.withReducible (Lean.Meta.isDefEq t synthNatExpr)
    return (← isN args[0]!) && (← isN args[1]!) && (← isN args[2]!)
  return false

private partial def natExprSize : Lean.Expr → Nat
  | .app f a => 1 + natExprSize f + natExprSize a
  | .mdata _ b => natExprSize b
  | _ => 1

private def natExprLt (a b : Lean.Expr) : Bool :=
  let sa := natExprSize a
  let sb := natExprSize b
  if sa != sb then sa < sb else Lean.Expr.quickLt a b

private def mkOrientedNatRule (a b pf : Lean.Expr) : Lean.MetaM NatEqRule := do
  if natExprLt b a then
    return { src := a, tgt := b, pf }
  else
    return { src := b, tgt := a, pf := ← Lean.Meta.mkEqSymm pf }

private def pushUniqueNatRule (rules : Array NatEqRule) (r : NatEqRule) : Array NatEqRule :=
  if r.src == r.tgt || rules.any (fun r' => r'.src == r.src && r'.tgt == r.tgt) then
    rules
  else
    rules.push r

/-- Perform one top-down structural rewrite step over `max`, `Nat.max`, `+`, `Nat.add`, and
`Nat.succ` using `rules`. When `useProveEq` is `true`, also match subterms provably equal to
`r.src` via `proveNatEq?` (guarded against ping-ponging on provably equal rule sides). -/
private partial def rewriteNatOnce (rules : Array NatEqRule) (e : Lean.Expr)
    (useProveEq : Bool) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e := e.consumeMData
  for r in rules do
    if e == r.src && e != r.tgt then
      return some (r.tgt, r.pf)
  if useProveEq then
    have eQ : Q(Nat) := e
    for r in rules do
      have srcQ : Q(Nat) := r.src
      have tgtQ : Q(Nat) := r.tgt
      if !(e.isFVar && r.src.isFVar) && e != r.tgt then
        if let some hMatch ← proveNatEq? eQ srcQ then
          if (← proveNatEq? eQ tgtQ).isNone then
            let pf ← Lean.Meta.mkEqTrans hMatch r.pf
            if !pf.hasSorry && !pf.hasMVar then
              return some (r.tgt, pf)
  if e.isAppOfArity ``Nat.succ 1 then
    let a := e.appArg!
    if let some (a', ha) ← rewriteNatOnce rules a useProveEq then
      let pf ← Lean.Meta.mkCongrArg e.appFn! ha
      return some (.app e.appFn! a', pf)
    return none
  if ← isNatBin e then
    let fnA := e.appFn!
    let fn := fnA.appFn!
    let a := fnA.appArg!
    let b := e.appArg!
    let ra ← rewriteNatOnce rules a useProveEq
    let rb ← rewriteNatOnce rules b useProveEq
    match ra, rb with
    | none, none => return none
    | some (a', ha), none =>
      let hfn ← Lean.Meta.mkCongrArg fn ha
      let pf ← Lean.Meta.mkCongrFun hfn b
      return some (.app (.app fn a') b, pf)
    | none, some (b', hb) =>
      let pf ← Lean.Meta.mkCongrArg fnA hb
      return some (.app fnA b', pf)
    | some (a', ha), some (b', hb) =>
      let hfn ← Lean.Meta.mkCongrArg fn ha
      let pf ← Lean.Meta.mkCongr hfn hb
      return some (.app (.app fn a') b', pf)
  return none

/-- Repeatedly rewrite `e` with `rules` for at most `maxSteps` passes.
Returns `(e', some pf)` with `pf : e = e'` if at least one step succeeded. -/
private def rewriteNatWithRules (rules : Array NatEqRule) (e : Lean.Expr)
    (useProveEq : Bool) (maxSteps : Nat := 16) :
    Lean.MetaM (Lean.Expr × Option Lean.Expr) := do
  let mut cur := e.consumeMData
  let mut accPf : Option Lean.Expr := none
  let mut steps := maxSteps
  while steps > 0 do
    steps := steps - 1
    match ← rewriteNatOnce rules cur useProveEq with
    | none => break
    | some (next, stepPf) =>
      if next == cur then break
      let nextPf ← match accPf with
        | none => pure stepPf
        | some prevPf => Lean.Meta.mkEqTrans prevPf stepPf
      if nextPf.hasSorry || nextPf.hasMVar then break
      cur := next
      accPf := some nextPf
  return (cur, accPf)

/-- Derive oriented inter-reduced rules from `baseRules` without removing the originals,
bounded to at most `baseRules.size * 2` total rules. -/
private def interReduceNatRules (baseRules : Array NatEqRule) : Lean.MetaM (Array NatEqRule) := do
  let mut out := baseRules
  let limit := baseRules.size * 2
  for i in [:baseRules.size] do
    if out.size ≥ limit then break
    let r := baseRules[i]!
    let mut others : Array NatEqRule := #[]
    for j in [:baseRules.size] do
      if j != i then
        others := others.push baseRules[j]!
    if others.isEmpty then continue
    let (src', hSrc?) ← rewriteNatWithRules others r.src false 8
    let (tgt', hTgt?) ← rewriteNatWithRules others r.tgt false 8
    if hSrc?.isNone && hTgt?.isNone then continue
    if src' == tgt' then continue
    let mut pf := r.pf
    if let some hSrc := hSrc? then
      pf ← Lean.Meta.mkEqTrans (← Lean.Meta.mkEqSymm hSrc) pf
    if let some hTgt := hTgt? then
      pf ← Lean.Meta.mkEqTrans pf hTgt
    if !pf.hasSorry && !pf.hasMVar then
      out := pushUniqueNatRule out (← mkOrientedNatRule src' tgt' pf)
  return out

private def finishRewriteEq? (lhs rhs lhs' rhs' : Q(Nat))
    (hL? hR? : Option Lean.Expr)
    (eqOrRefl : (a b : Q(Nat)) → Lean.MetaM (Option Q($a = $b))) :
    Lean.MetaM (Option Q($lhs = $rhs)) := do
  if hL?.isNone && hR?.isNone then return none
  let some hMid ← eqOrRefl lhs' rhs' | return none
  let mut pf : Lean.Expr := hMid
  if let some hL := hL? then
    pf ← Lean.Meta.mkEqTrans hL pf
  if let some hR := hR? then
    pf ← Lean.Meta.mkEqTrans pf (← Lean.Meta.mkEqSymm hR)
  if !pf.hasSorry && !pf.hasMVar then
    return some pf
  return none

/-- Close a `Nat` equality goal `lhs = rhs` using local `Nat` equality hypotheses:
first via top-level single-hypothesis chaining, then via oriented structural congruence
rewriting under `max`, `Nat.max`, `+`, `Nat.add`, and `Nat.succ` (without unfolding `Nat.max`). -/
private def tryNatEqViaHyp? (lhs rhs : Q(Nat)) : Lean.MetaM (Option Q($lhs = $rhs)) := do
  let lctx ← Lean.getLCtx
  let eqOrRefl (a b : Q(Nat)) : Lean.MetaM (Option Q($a = $b)) := do
    if a == b then return some (← Lean.Meta.mkEqRefl a)
    proveNatEq? a b
  let mut hyps : Array (Q(Nat) × Q(Nat) × Lean.Expr) := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty := (← Lean.instantiateMVars decl.type).consumeMData
    let some (dEqTy, dLhs, dRhs) := dty.eq? | continue
    let isNatH := dEqTy.isConstOf ``Nat ||
      (← Lean.Meta.withReducible (Lean.Meta.isDefEq dEqTy q(Nat)))
    if !isNatH then continue
    let dLhs := dLhs.consumeMData
    let dRhs := dRhs.consumeMData
    if dLhs == dRhs then continue
    hyps := hyps.push (dLhs, dRhs, decl.toExpr)
  if hyps.isEmpty then return none
  -- Fast path: top-level chaining with a single local hypothesis.
  for (dLhs, dRhs, dPf) in hyps do
    have dLhs : Q(Nat) := dLhs
    have dRhs : Q(Nat) := dRhs
    let dPf : Q($dLhs = $dRhs) := dPf
    if let some h₁ ← eqOrRefl lhs dLhs then
      if let some h₂ ← eqOrRefl dRhs rhs then
        let pf : Q($lhs = $rhs) := q(($h₁).trans (($dPf).trans $h₂))
        if !pf.hasSorry && !pf.hasMVar then return some pf
    if let some h₁ ← eqOrRefl lhs dRhs then
      if let some h₂ ← eqOrRefl dLhs rhs then
        let pf : Q($lhs = $rhs) := q(($h₁).trans (($dPf).symm.trans $h₂))
        if !pf.hasSorry && !pf.hasMVar then return some pf
  -- Structural congruence rewriting with one or more oriented local hypotheses.
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  let restore : Lean.MetaM (Option Q($lhs = $rhs)) := do
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return none
  try
    let mut baseRules : Array NatEqRule := #[]
    for (dLhs, dRhs, dPf) in hyps do
      baseRules := pushUniqueNatRule baseRules (← mkOrientedNatRule dLhs dRhs dPf)
    if baseRules.isEmpty then return ← restore
    let rules := (← interReduceNatRules baseRules).qsort fun r1 r2 =>
      if r1.tgt != r2.tgt then natExprLt r1.tgt r2.tgt
      else natExprLt r2.src r1.src
    -- Exact structural rewrite pass.
    let (lhs', hL?) ← rewriteNatWithRules rules lhs false
    let (rhs', hR?) ← rewriteNatWithRules rules rhs false
    if let some pf ← finishRewriteEq? lhs rhs lhs' rhs' hL? hR? eqOrRefl then
      return some pf
    -- Bounded `proveNatEq?`-guided rewrite pass for reassociated `max` subterms.
    if hyps.size ≤ 8 then
      let mut maxTotal := countMaxNodes lhs + countMaxNodes rhs
      for (dLhs, dRhs, _) in hyps do
        maxTotal := maxTotal + countMaxNodes dLhs + countMaxNodes dRhs
      if maxTotal ≤ 64 then
        let (lhs2, hL2?) ← rewriteNatWithRules rules lhs true
        let (rhs2, hR2?) ← rewriteNatWithRules rules rhs true
        if let some pf ← finishRewriteEq? lhs rhs lhs2 rhs2 hL2? hR2? eqOrRefl then
          return some pf
    return ← restore
  catch _ =>
    return ← restore

mutual
/-- Peel matching application heads using `mkCongrFun`/`mkCongrArg`/`mkCongr`
without invoking raw tactic `congr 1` (which can unfold `Nat.max`). -/
private partial def proveCompatCongr? (lhs rhs : Lean.Expr) (fuel : Nat) :
    Lean.MetaM (Option Lean.Expr) := do
  if fuel == 0 then return none
  let fnL := lhs.getAppFn
  let fnR := rhs.getAppFn
  let argsL := lhs.getAppArgs
  let argsR := rhs.getAppArgs
  if fnL != fnR || argsL.size != argsR.size || argsL.size == 0 then
    return none
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  let restore : Lean.MetaM (Option Lean.Expr) := do
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return none
  try
    let mut hEq : Option Lean.Expr := none
    let mut curL := fnL
    let mut curR := fnR
    for i in [:argsL.size] do
      let a := argsL[i]!
      let b := argsR[i]!
      if a == b then
        if let some h := hEq then
          hEq := some (← Lean.Meta.mkCongrFun h a)
        curL := .app curL a
        curR := .app curR b
      else
        let argTy ← Lean.Meta.inferType a
        let argTyR ← Lean.Meta.inferType b
        if !(argTy == argTyR || (← Lean.Meta.withReducible (Lean.Meta.isDefEq argTy argTyR))) then
          return ← restore
        let fTy ← Lean.Meta.withReducible (Lean.Meta.whnf (← Lean.Meta.inferType curL))
        match fTy with
        | .forallE _ _ body _ => if body.hasLooseBVars then return ← restore
        | _ => return ← restore
        let eqPf ← Lean.Meta.mkEq a b
        let subMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar eqPf
        if !(← proveCompatGoal subMVar.mvarId! (fuel - 1)) then
          return ← restore
        let hab ← Lean.instantiateMVars subMVar
        if hab.hasSorry || hab.hasMVar then return ← restore
        match hEq with
        | none =>
          hEq := some (← Lean.Meta.mkCongrArg curL hab)
        | some h =>
          hEq := some (← Lean.Meta.mkCongr h hab)
        curL := .app curL a
        curR := .app curR b
    match hEq with
    | none => return some (← Lean.Meta.mkEqRefl lhs)
    | some h =>
      if h.hasSorry || h.hasMVar then return ← restore
      return some h
  catch _ =>
    return ← restore

/-- Prove `mvarId` using structural reflexivity, assumption, `proveNatEq?`/`proveNameEq?`/
`proveExprEq?`, `proveNatArgProjCongr?`, structural `mkCongr` congruence, and guarded `omega`
on `Nat`/`False` leaves (supporting non-fvar equalities like `max u v = u` and
`max u v = max v u`). Restores metavariable state and message log whenever returning `false`. -/
private partial def proveCompatGoal (mvarId : Lean.MVarId) (fuel : Nat := 32) :
    Lean.MetaM Bool := do
  if fuel == 0 then return false
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  let restore : Lean.MetaM Bool := do
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return false
  try
    mvarId.withContext do
      let ty := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
      if ty.isAppOfArity ``And 2 then
        let subgoals ← mvarId.applyConst ``And.intro
        match subgoals with
        | [g1, g2] =>
          if (← proveCompatGoal g1 (fuel - 1)) && (← proveCompatGoal g2 (fuel - 1)) then
            return true
          return ← restore
        | _ => return ← restore
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhs := lhs.consumeMData
        let rhs := rhs.consumeMData
        -- Fast exact/reducible reflexivity check without unfolding `Nat.max`.
        if lhs == rhs || (← Lean.Meta.withReducible (Lean.Meta.isDefEq lhs rhs)) then
          mvarId.assign (← Lean.Meta.mkEqRefl lhs)
          return true
        -- Try `assumption` and `symm; assumption` without unfolding `Nat.max`.
        if ← tryAssumptionNoUnfold mvarId ty then
          return true
        let hasMax := hasMaxNode lhs || hasMaxNode rhs
        -- On `Nat` equalities, try structural `max` proof before guarded `omega`.
        let isNat := eqTy.isConstOf ``Nat ||
          (← Lean.Meta.withReducible (Lean.Meta.isDefEq eqTy q(Nat)))
        if isNat then
          if let some pf ← proveNatEq? lhs rhs then
            if !pf.hasSorry && !pf.hasMVar then
              mvarId.assign pf
              return true
          if let some pf ← tryNatEqViaHyp? lhs rhs then
            mvarId.assign pf
            return true
          if countMaxNodes lhs + countMaxNodes rhs ≤ 3 && (← ctxMaxNodes ty) ≤ 6 then
            if let some [] ← tryRunTactic mvarId do
                Lean.Elab.Tactic.evalTactic (← `(tactic|
                  try simp only [Nat.add_zero, Nat.succ_eq_add_one] at *))
                Lean.Elab.Tactic.evalTactic (← `(tactic| omega)) then
              return true
        -- On `Lean.Name` equalities, try structural proof without unfolding `Nat.max`.
        let isName := eqTy.isConstOf ``Lean.Name ||
          (← Lean.Meta.withReducible (Lean.Meta.isDefEq eqTy q(Lean.Name)))
        if isName then
          if let some pf ← proveNameEq? lhs rhs then
            if !pf.hasSorry && !pf.hasMVar then
              mvarId.assign pf
              return true
        -- On `Expr Lean.Name` equalities, try structural proof and `CheckedAx`/`CheckedDef`
        -- projection congruence (including local-context `Nat` equalities).
        let isExpr := (eqTy.isAppOfArity ``Expr 1 && eqTy.getAppArgs[0]!.isConstOf ``Lean.Name) ||
          (← Lean.Meta.withReducible (Lean.Meta.isDefEq eqTy q(Expr Lean.Name)))
        if isExpr then
          if let some pf ← proveExprEq? lhs rhs then
            if !pf.hasSorry && !pf.hasMVar then
              mvarId.assign pf
              return true
          let proveNatViaCompat : (a b : Q(Nat)) → Lean.MetaM (Option Q($a = $b)) :=
            fun a b => do
              let mv ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar q($a = $b)
              if ← proveCompatGoal mv.mvarId! (fuel - 1) then
                let pf ← Lean.instantiateMVars mv
                if !pf.hasSorry && !pf.hasMVar then
                  return some pf
              return none
          if let some pf ← proveNatArgProjCongr? lhs rhs proveNatViaCompat then
            if !pf.hasSorry && !pf.hasMVar then
              mvarId.assign pf
              return true
        -- Normalize `Name.mkNum` if present before structural congruence.
        if lhs.getAppFn.isConstOf ``Lean.Name.mkNum ||
            rhs.getAppFn.isConstOf ``Lean.Name.mkNum then
          let sBefore ← Lean.saveState
          let logBefore ← Lean.Core.getMessageLog
          match ← tryRunTactic mvarId
              (Lean.Elab.Tactic.evalTactic (← `(tactic| simp only [Lean.Name.mkNum]))) with
          | some [] => return true
          | some [g'] =>
            if ← proveCompatGoal g' (fuel - 1) then
              return true
            Lean.restoreState sBefore
            Lean.Core.setMessageLog logBefore
          | some _ =>
            Lean.restoreState sBefore
            Lean.Core.setMessageLog logBefore
          | none => pure ()
        -- Peel matching heads using `mkCongrFun`/`mkCongrArg`/`mkCongr`.
        if let some pf ← proveCompatCongr? lhs rhs (fuel - 1) then
          mvarId.assign pf
          return true
        -- Only fall back to raw tactics when no `max` node is present on either side.
        if !hasMax then
          if let some [] ← tryRunTactic mvarId
              (Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))) then
            return true
          if let some [] ← tryRunTactic mvarId
              (Lean.Elab.Tactic.evalTactic
                (← `(tactic| first | assumption | (symm; assumption)))) then
            return true
          if lhs.getAppFn == rhs.getAppFn && lhs.getAppArgs.size == rhs.getAppArgs.size &&
              lhs.getAppArgs.size > 0 then
            let sBefore ← Lean.saveState
            let logBefore ← Lean.Core.getMessageLog
            if let some sgs ← tryRunTactic mvarId
                (Lean.Elab.Tactic.evalTactic (← `(tactic| congr 1))) then
              let mut ok := true
              for sg in sgs do
                let sgTy ← Lean.instantiateMVars (← sg.getType)
                if sgTy == ty then
                  ok := false
                  break
                if !(← proveCompatGoal sg (fuel - 1)) then
                  ok := false
                  break
              if ok then return true
              Lean.restoreState sBefore
              Lean.Core.setMessageLog logBefore
      if ty.isConstOf ``False then
        if (← ctxMaxNodes ty) ≤ 6 then
          if let some [] ← tryRunTactic mvarId do
              Lean.Elab.Tactic.evalTactic (← `(tactic|
                try simp only [Nat.add_zero, Nat.succ_eq_add_one] at *))
              Lean.Elab.Tactic.evalTactic (← `(tactic| omega)) then
            return true
      return ← restore
  catch _ =>
    return ← restore
end

/-- Prove `c' = c → A' = A ∧ l' = l` by reducing `CheckedAx` projections, decomposing
`Name.mkNum` equalities, eliminating fvar equalities, and closing remaining goals via
structural congruence + `assumption` / `omega` without `simp_all` blowup. -/
def proveCompatEq (c' c : Q(Lean.Name))
    (A' A : Q(Expr Lean.Name)) (l' l : Q(Nat)) :
    Lean.MetaM (Option Q($c' = $c → $A' = $A ∧ $l' = $l)) := do
  let c'r ← reduceNameProj c'
  let cr ← reduceNameProj c
  have : $c'r =Q $c' := .unsafeIntro
  have : $cr =Q $c := .unsafeIntro
  if let some hne ← proveNameNe c'r cr then
    return some q(fun h => False.elim ($hne h))
  let A'r : Q(Expr Lean.Name) := match ← reduceAxProj? A' with | some x => x | none => A'
  let Ar : Q(Expr Lean.Name) := match ← reduceAxProj? A with | some x => x | none => A
  let l'r : Q(Nat) := match ← reduceAxProj? l' with | some x => x | none => l'
  let lr : Q(Nat) := match ← reduceAxProj? l with | some x => x | none => l
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  let restore {α} : Lean.MetaM (Option α) := do
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return none
  try
    let mvar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar q($c'r = $cr → $A'r = $Ar ∧ $l'r = $lr)
    let (_, mid) ← mvar.mvarId!.intro1P
    let goals1 ← runTacticInMeta mid do
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        simp only [Lean.Name.mkNum, Lean.Name.num.injEq,
          Nat.add_right_cancel_iff, Nat.succ.injEq, true_and, and_true,
          false_and, and_false, reduceCtorEq] at *))
    match goals1 with
    | [] =>
      let pf ← Lean.instantiateMVars mvar
      if !pf.hasSorry && !pf.hasMVar then return some pf
      return ← restore
    | [g1] =>
      let some g2 ← eliminateEqHyps g1 | return ← restore
      if ← proveCompatGoal g2 then
        let pf ← Lean.instantiateMVars mvar
        if !pf.hasSorry && !pf.hasMVar then
          return some pf
      -- Try deriving a contradiction from the remaining `Nat` hypotheses.
      let maxNodes ← g2.withContext do
        ctxMaxNodes (← Lean.instantiateMVars (← g2.getType))
      if maxNodes ≤ 6 then
        if let some [] ← tryRunTactic g2 do
            Lean.Elab.Tactic.evalTactic (← `(tactic|
              try simp only [Nat.add_zero, Nat.succ_eq_add_one] at *))
            Lean.Elab.Tactic.evalTactic (← `(tactic| exfalso; omega)) then
          let pf ← Lean.instantiateMVars mvar
          if !pf.hasSorry && !pf.hasMVar then
            return some pf
      return ← restore
    | _ => return ← restore
  catch _ => return ← restore

inductive AxiomsView (E : Q(Axioms Lean.Name)) where
  | empty (u : Q(Nat)) (h : $E =Q Axioms.empty Lean.Name $u)
  | withUMax (E' : Q(Axioms Lean.Name)) (u : Q(Nat)) (h : $E =Q Axioms.withUMax $E' $u)
  | snoc (E' : Q(Axioms Lean.Name)) (l : Q(Nat)) (c' : Q(Lean.Name))
      (A : Q(Expr Lean.Name)) (A_cl : Q(($A).isClosed))
      (h : $E =Q Axioms.snoc $E' $l $c' $A $A_cl)
  | other

def viewAxioms (E : Q(Axioms Lean.Name)) : AxiomsView E :=
  if E.isAppOfArity ``Axioms.empty 2 then
    match E.getAppArgs with
    | #[_, u] => .empty u .unsafeIntro
    | _ => .other
  else if E.isAppOfArity ``Axioms.withUMax 3 then
    match E.getAppArgs with
    | #[_, E', u] => .withUMax E' u .unsafeIntro
    | _ => .other
  else if E.isAppOfArity ``Axioms.snoc 6 then
    match E.getAppArgs with
    | #[_, E', l, c', A, A_cl] => .snoc E' l c' A A_cl .unsafeIntro
    | _ => .other
  else .other

partial def lookupAxiom (E : Q(Axioms Lean.Name)) (c : Q(Lean.Name)) : Lean.MetaM
    ((A : Q(Expr Lean.Name)) × (l : Q(Nat)) × Q(∃ h, $E $c = some ⟨($A, $l), h⟩) ⊕
      Q($E $c = none)) := do
  match viewAxioms E with
  | .empty _ _ =>
    return .inr q(rfl)
  | .withUMax E' _ _ =>
    return ← lookupAxiom E' c
  | .snoc E' l c' A A_cl _ =>
    if let some hname ← proveNameEq? q($c') q($c) then
      let hget : Q((Axioms.snoc $E' $l $c' $A $A_cl) $c' = some ⟨($A, $l), $A_cl⟩) :=
        q(Axioms.snoc_get $E' $l $c' $A $A_cl)
      return Sum.inl ⟨q($A), q($l), q(⟨$A_cl, ($hname) ▸ $hget⟩)⟩
    if let some hne ← proveNameNe q($c') q($c) then
      match ← lookupAxiom q($E') q($c) with
      | .inl ⟨A_hit, l_hit, h⟩ =>
        let hpf : Q(∃ h, (Axioms.snoc $E' $l $c' $A $A_cl) $c = some ⟨($A_hit, $l_hit), h⟩) :=
          q(Exists.elim $h fun hcl heq =>
            ⟨hcl, (ite_eq_right ($hne).symm).trans heq⟩)
        return .inl ⟨A_hit, l_hit, hpf⟩
      | .inr h =>
        let hpf : Q((Axioms.snoc $E' $l $c' $A $A_cl) $c = none) :=
          q((ite_eq_right ($hne).symm).trans $h)
        return .inr hpf
    -- Fallback for incomparable symbolic instantiations of the same polymorphic schema
    -- (e.g. `sorryAx u` vs `sorryAx v`): split on `c = c'`.
    match ← lookupAxiom q($E') q($c) with
    | .inl ⟨A_hit, l_hit, h⟩ =>
      if let some hcompat ← proveCompatEq q($c') q($c) q($A) q($A_hit) q($l) q($l_hit) then
        let hpf : Q(∃ h, (Axioms.snoc $E' $l $c' $A $A_cl) $c = some ⟨($A_hit, $l_hit), h⟩) :=
          q(Exists.elim $h fun hcl heq =>
            ⟨hcl, by_cases (p := $c = $c')
              (fun he => by
                have hsplit := $hcompat he.symm
                exact (ite_eq_left he).trans
                  (congrArg some (Subtype.ext (Prod.ext hsplit.1 hsplit.2))))
              (fun he => (ite_eq_right he).trans heq)⟩)
        return .inl ⟨A_hit, l_hit, hpf⟩
    | .inr _ => pure ()
    throwError "could not determine whether\
        {Lean.indentExpr q($c') |>.nest 2}\
      {Lean.indentD "="}\
        {Lean.indentExpr c |>.nest 2}"
  | .other =>
    if E.isAppOfArity ``CheckedAx.snocAxioms 3 then
      let E' : Q(Axioms Lean.Name) ← Lean.Meta.unfoldDefinition E
      have : $E' =Q $E := .unsafeIntro
      match ← lookupAxiom E' c with
      | .inl ⟨A, l, h⟩ => return .inl ⟨A, l, q($h)⟩
      | .inr h => return .inr q($h)
    throwError "unsupported axiom environment{Lean.indentExpr E}"

/-- Reduce `E.uMax` structurally without unfolding `max`. -/
partial def getAxiomsUMaxEq (E : Q(Axioms Lean.Name)) :
    Lean.MetaM ((u : Q(Nat)) × Q(($E).uMax = $u)) := do
  match viewAxioms E with
  | .empty u _ =>
    return ⟨u, q(rfl)⟩
  | .snoc E' _ _ _ _ _ =>
    return ← getAxiomsUMaxEq E'
  | .withUMax E' u _ =>
    let ⟨u', hu'⟩ ← getAxiomsUMaxEq E'
    let ⟨r, hr⟩ ← simplifyNat q(max $u' $u)
    return ⟨r, q((congrArg (fun x => max x $u) $hu').trans $hr)⟩
  | .other =>
    if E.isAppOfArity ``CheckedAx.snocAxioms 3 then
      let E' : Q(Axioms Lean.Name) ← Lean.Meta.unfoldDefinition E
      have : $E' =Q $E := .unsafeIntro
      let ⟨u, hu⟩ ← getAxiomsUMaxEq E'
      return ⟨u, q($hu)⟩
    return ⟨q(($E).uMax), q(rfl)⟩

partial def checkAxiomsLe (E E' : Q(Axioms Lean.Name)) : Lean.MetaM Q($E ≤ $E') := do
  match viewAxioms E with
  | .empty u _ =>
    let ⟨u', hu'⟩ ← getAxiomsUMaxEq E'
    let hu ← leNat q($u) u'
    return q(Axioms.empty_le $E' (($hu').symm ▸ $hu))
  | .withUMax E₀ u _ =>
    let le ← checkAxiomsLe q($E₀) q($E')
    let ⟨u', hu'⟩ ← getAxiomsUMaxEq E'
    let hu ← leNat q($u) u'
    return q(⟨Nat.max_le.mpr ⟨($le).1, ($hu').symm ▸ $hu⟩, ($le).2⟩)
  | .snoc E₀ l' c' A' A_cl _ =>
    let le ← checkAxiomsLe q($E₀) q($E')
    let .inl ⟨A, l, En⟩ ← lookupAxiom q($E') q($c')
      | throwError "could not prove that '{c'}' is contained in{Lean.indentExpr E'}"
    let some hA ← proveExprEq? q($A) q($A')
      | throwError "type mismatch for axiom '{c'}':{Lean.indentExpr A}\nvs{Lean.indentExpr A'}"
    let lr : Q(Nat) := match ← reduceAxProj? l with | some x => x | none => l
    let l'r : Q(Nat) := match ← reduceAxProj? l' with | some x => x | none => l'
    let hl : Q($l = $l') ← equateNat q($lr) q($l'r)
    return q(
      let ⟨_, h⟩ := $En
      Axioms.snoc_le $le $l' $c' $A' $A_cl
        (h.trans (congrArg some (Subtype.ext (Prod.ext $hA $hl)))))
  | .other =>
    if E.isAppOfArity ``CheckedAx.snocAxioms 3 then
      let E ← Lean.Meta.unfoldDefinition E
      return ← checkAxiomsLe E E'
    throwError "could not prove\
        {Lean.indentExpr E |>.nest 2}\
      {Lean.indentD "≤"}\
        {Lean.indentExpr E' |>.nest 2}"

/-- Extract the `.l` field of a `CheckedDef` or `CheckedAx` without unfolding `max`. -/
private def projDefOrAxLvl (e : Q(Nat)) (_obj : Lean.Expr) :
    Lean.MetaM ((r : Q(Nat)) × Q($e = $r)) := do
  match ← reduceAxProj? e with
  | some lRaw =>
    have lRaw : Q(Nat) := lRaw
    have : $lRaw =Q $e := .unsafeIntro
    let ⟨r, hr⟩ ← simplifyNat lRaw
    return ⟨r, hr⟩
  | none =>
    simplifyNat e

/-- Synthesize the universe level of an expression given the context levels,
handling `CheckedDef.val` and `CheckedAx.val` in O(1) without unfolding their bodies. -/
partial def evalSynthLvlFast (lvls : Q(List Nat)) (e' : Q(Expr Lean.Name)) :
    Lean.MetaM ((l : Q(Nat)) × Q(synthLvl.go $lvls $e' = $l)) := do
  match e' with
  | ~q(@CheckedDef.val _ $E' $defn) =>
    let ⟨l, hl⟩ ← projDefOrAxLvl q(($defn).l) defn
    return ⟨l, q(((synthLvl_go_of_isClosed ($defn).val ($defn).wf_val.isClosed $lvls).trans
      ($defn).wf_val.lvl_eq_synthLvl.symm).trans $hl)⟩
  | ~q(CheckedAx.val $ax) =>
    let ⟨l, hl⟩ ← projDefOrAxLvl q(($ax).l) ax
    return ⟨l, q(((synthLvl_go_of_isClosed ($ax).val ($ax).wf_val.isClosed $lvls).trans
      ($ax).wf_val.lvl_eq_synthLvl.symm).trans $hl)⟩
  | ~q(.ax _ $A) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls A
    return ⟨l, hl⟩
  | ~q(.bvar $i) =>
    let ⟨r, hr⟩ ← evalNatListGetD lvls i
    return ⟨r, hr⟩
  | ~q(.pi $A $B) | ~q(.sigma $A $B) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls A
    let ⟨k', hk'⟩ ← evalSynthLvlFast q($k :: $lvls) B
    let ⟨l, hl⟩ ← simplifyNat q(max $k $k')
    return ⟨l, q((congrArg₂ max $hk
      ((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hk')).trans $hl)⟩
  | ~q(.Id $A _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls A
    return ⟨l, hl⟩
  | ~q(.lam $A $b) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls A
    let ⟨k', hk'⟩ ← evalSynthLvlFast q($k :: $lvls) b
    let ⟨l, hl⟩ ← simplifyNat q(max $k $k')
    return ⟨l, q((congrArg₂ max $hk
      ((congrArg (fun x => synthLvl.go (x :: $lvls) $b) $hk).trans $hk')).trans $hl)⟩
  | ~q(.app $B _ $a) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls a
    let ⟨l, hl⟩ ← evalSynthLvlFast q($k :: $lvls) B
    return ⟨l, q((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hl)⟩
  | ~q(.pair _ $t $u) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls t
    let ⟨k', hk'⟩ ← evalSynthLvlFast lvls u
    let ⟨l, hl⟩ ← simplifyNat q(max $k $k')
    return ⟨l, q((congrArg₂ max $hk $hk').trans $hl)⟩
  | ~q(.fst $A _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls A
    return ⟨l, hl⟩
  | ~q(.snd $A $B _) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls A
    let ⟨l, hl⟩ ← evalSynthLvlFast q($k :: $lvls) B
    return ⟨l, q((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hl)⟩
  | ~q(.refl $t) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls t
    return ⟨l, hl⟩
  | ~q(.idRec _ _ $r _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls r
    return ⟨l, hl⟩
  | ~q(.univ $n) =>
    let ⟨l, hl⟩ ← simplifyNat q($n + 1)
    return ⟨l, hl⟩
  | ~q(.el $a) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls a
    let ⟨l, hl⟩ ← simplifyNat q($k - 1)
    return ⟨l, q((congrArg (· - 1) $hk).trans $hl)⟩
  | ~q(.code $A) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls A
    let ⟨l, hl⟩ ← simplifyNat q($k + 1)
    return ⟨l, q((congrArg (· + 1) $hk).trans $hl)⟩
  | e =>
    let ⟨l, hl⟩ ← simplifyNat q(synthLvl.go $lvls $e)
    return ⟨l, hl⟩

private theorem ax_lookup_cast {E : Axioms Lean.Name} {c : Lean.Name}
    {A A' : Expr Lean.Name} {l : Nat} (hA : A = A')
    (h : ∃ hcl, E c = some ⟨(A', l), hcl⟩) :
    ∃ hcl, E c = some ⟨(A, l), hcl⟩ :=
  hA ▸ h

private theorem wk_closed_val {E E' : Axioms Lean.Name} {Γ : Ctx Lean.Name} {l l' : Nat}
    {vT : Val Lean.Name} {T t : Expr Lean.Name}
    (Γwf : WfCtx E Γ) (le : E' ≤ E) (hl : l = l')
    (hvt : ValEqTp E' [] l' vT T) (ht : E' ∣ [] ⊢[l'] t : T) :
    ∃ T', ValEqTp E Γ l vT T' ∧ (E ∣ Γ ⊢[l] t : T') := by
  subst hl
  induction Γ
  · exact ⟨_, hvt.of_axioms_le le, ht.of_axioms_le le⟩
  · rename_i ih
    have B := Γwf.inv_snoc
    have ⟨_, vA, t'⟩ := ih B.wf_ctx
    refine ⟨_, vA.wk B, ?_⟩
    convert t'.subst (WfSb.wk B) using 1
    rw [Expr.subst_of_isClosed _ ht.isClosed]

mutual
variable (E : Q(Axioms Lean.Name)) (Ewf : Q(($E).Wf))

partial def checkTp (vΓ : Q(TpEnv Lean.Name)) (l : Q(Nat)) (T : Q(Expr Lean.Name)) :
    TypecheckerM Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → $E ∣ Γ ⊢[$l] ($T)) :=
  Lean.withTraceNode (ε := Lean.Exception) traceClsTypechecker (fun
    | .ok _ => return m!"✅️ {vΓ} ⊢[{l}] {T}"
    | .error _ => return m!"❌️ {vΓ} ⊢[{l}] {T}") do
  let key := (⟨vΓ⟩, ⟨l⟩, ⟨T⟩)
  if let some pf := (← get).checkTp[key]? then return pf
  eventually (fun pf =>
    modify fun st => { st with checkTp := st.checkTp.insert key pf }) do
  match T with
  | ~q(.pi $A $B) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFast q($k :: ($vΓ).toLvls) q($B)
    let leq ← equateNat q($l) q(max $k $k')
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($k') q($B)
    return q(fun vΓ =>
      $leq ▸ WfTp.pi ($Bwf (vΓ.snoc ($vAeq vΓ ($Awf vΓ)))))
  | ~q(.sigma $A $B) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFast q($k :: ($vΓ).toLvls) q($B)
    let leq ← equateNat q($l) q(max $k $k')
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($k') q($B)
    return q(fun vΓ =>
      $leq ▸ WfTp.sigma ($Bwf (vΓ.snoc ($vAeq vΓ ($Awf vΓ)))))
  | ~q(.Id $A $a $b) => do
    let Awf ← checkTp q($vΓ) q($l) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let awf ← checkTm q($vΓ) q($l) q($vA) q($a)
    let bwf ← checkTm q($vΓ) q($l) q($vA) q($b)
    return q(fun vΓ =>
      have := $vAeq vΓ ($Awf vΓ)
      WfTp.Id ($awf vΓ this) ($bwf vΓ this))
  | ~q(.univ $n) => do
    let ln ← equateNat q($l) q($n + 1)
    let ⟨uMax, huMax⟩ ← getAxiomsUMaxEq E
    let nmax ← ltNat q($n) uMax
    return q(fun vΓ =>
      $ln ▸ WfTp.univ vΓ.wf_ctx (($huMax).symm ▸ $nmax))
  | ~q(.el $a) => do
    let ⟨uMax, huMax⟩ ← getAxiomsUMaxEq E
    let lmax ← ltNat q($l) uMax
    let awf ← checkTm q($vΓ) q($l + 1) q(.univ $l) q($a)
    return q(fun vΓ =>
      WfTp.el ($awf vΓ (ValEqTp.univ vΓ.wf_ctx (($huMax).symm ▸ $lmax))))
  | T => throwError "expected a type, got{Lean.indentExpr T}"

partial def checkTm (vΓ : Q(TpEnv Lean.Name)) (l : Q(Nat))
    (vT : Q(Val Lean.Name)) (t : Q(Expr Lean.Name)) :
    TypecheckerM Q(∀ {Γ T}, TpEnvEqCtx $E $vΓ Γ → ValEqTp $E Γ $l $vT T →
      $E ∣ Γ ⊢[$l] ($t) : T) := do
  Lean.withTraceNode (ε := Lean.Exception) traceClsTypechecker (fun
    | .ok _ => return m!"✅️ {vΓ} ⊢[{l}] {t} ⇐ {vT}"
    | .error _ => return m!"❌️ {vΓ} ⊢[{l}] {t} ⇐ {vT}") do
  let key := (⟨vΓ⟩, ⟨l⟩, ⟨vT⟩, ⟨t⟩)
  if let some pf := (← get).checkTm[key]? then return pf
  eventually (fun pf =>
    modify fun st => { st with checkTm := st.checkTm.insert key pf }) do
  /- We could do something more bidirectional,
  but all terms synthesize (thanks to extensive annotations). -/
  let ⟨vU, tU⟩ ← synthTm q($vΓ) q($l) q($t)
  let eq ← equateTp q(($vΓ).length) q($l) q($vU) q($vT)
  return q(by as_aux_lemma =>
    introv vΓ vT
    have ⟨_, vU, t⟩ := $tU vΓ
    apply t.conv <| $eq vΓ.length_eq vU vT
  )

-- TODO: infer rather than check universe level?
partial def synthTm (vΓ : Q(TpEnv Lean.Name)) (l : Q(Nat)) (t : Q(Expr Lean.Name)) :
    TypecheckerM ((vT : Q(Val Lean.Name)) × Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ →
      ∃ T, ValEqTp $E Γ $l $vT T ∧ ($E ∣ Γ ⊢[$l] ($t) : T))) :=
  Lean.withTraceNode (ε := Lean.Exception) traceClsTypechecker (fun
    | .ok ⟨vT, _⟩ => return m!"✅️ {vΓ} ⊢[{l}] {t} ⇒ {vT}"
    | .error _ => return m!"❌️ {vΓ} ⊢[{l}] {t} ⇒ _") do
  let key := (⟨vΓ⟩, ⟨l⟩, ⟨t⟩)
  if let some (v, pf) := (← get).synthTm[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with synthTm := st.synthTm.insert key (v, pf) }) do
  match t with
  | ~q(@CheckedDef.val _ $E' $defn) => do
    -- Ensure the definition uses a subset of the available axioms.
    let le ← checkAxiomsLe q($E') q($E)
    let ⟨dl, hdl⟩ ← projDefOrAxLvl q(($defn).l) defn
    let hl ← equateNat q($l) dl
    let nfTp : Q(Val Lean.Name) :=
      match ← reduceAxProj? q(($defn).nfTp) with
      | some v => v
      | none => q(($defn).nfTp)
    have : $nfTp =Q ($defn).nfTp := .unsafeIntro
    return ⟨nfTp, q(fun vΓ =>
      wk_closed_val vΓ.wf_ctx $le (($hl).trans ($hdl).symm) ($defn).wf_nfTp ($defn).wf_val)⟩
  | ~q(CheckedAx.val $ax) => do
    let le ← checkAxiomsLe q(($ax).snocAxioms) q($E)
    let ⟨al, hal⟩ ← projDefOrAxLvl q(($ax).l) ax
    let hl ← equateNat q($l) al
    let nfTp : Q(Val Lean.Name) :=
      match ← reduceAxProj? q(($ax).nfTp) with
      | some v => v
      | none => q(($ax).nfTp)
    have : $nfTp =Q ($ax).nfTp := .unsafeIntro
    return ⟨nfTp, q(fun vΓ =>
      wk_closed_val vΓ.wf_ctx $le (($hl).trans ($hal).symm)
        (($ax).wf_nfTp.of_axioms_le ($ax).le_snocAxioms) ($ax).wf_val)⟩
  | ~q(.ax $c $A) => do
    let .inl ⟨A', l', get⟩ ← lookupAxiom q($E) q($c)
      | throwError "could not find constant '{c}' in environment{Lean.indentExpr E}"
    let leq ← equateNat q($l) q($l')
    let some hA ← proveExprEq? q($A) q($A')
      | throwError "type mismatch for axiom '{c}':{Lean.indentExpr A}\nvs{Lean.indentExpr A'}"
    let get' : Q(∃ h, $E $c = some ⟨($A, $l'), h⟩) := q(ax_lookup_cast $hA $get)
    -- NOTE: could also evaluate in empty environment here and then weaken `ValEqTp`;
    -- I think it makes no difference.
    let ⟨vA, vApost⟩ ← evalTpId q($vΓ) q($A)
    return ⟨vA, q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      have ⟨_, Ec⟩ := $get'
      have := $vApost vΓ (($Ewf).atCtx vΓ.wf_ctx Ec)
      refine ⟨_, this, .ax vΓ.wf_ctx Ec this.wf_tp⟩
    )⟩
  | ~q(.bvar $i) => do
    let ⟨vA, m, lk⟩ ← lookupVar q($vΓ) q($i)
    let lm ← equateNat q($l) q($m)
    return ⟨vA, q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, lk⟩ := $lk vΓ
      subst_vars
      exact ⟨_, vA, WfTm.bvar vΓ.wf_ctx lk⟩
    )⟩
  | ~q(.lam $A $b) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFast q($k :: ($vΓ).toLvls) q($b)
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let ⟨vB, bB⟩ ← synthTm q(($vA, $k) :: $vΓ) q($k') q($b)
    let lmax ← equateNat q($l) q(max $k $k')
    return ⟨q(.pi $k $k' $vA (.of_val ($vΓ).toEnv $vB)), q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      have A := $Awf vΓ
      have vA := $vAeq vΓ A
      have ⟨B, vB, b⟩ := $bB (vΓ.snoc vA)
      refine ⟨.pi $A B, ?_, WfTm.lam b⟩
      apply ValEqTp.pi vA
      convert ClosEqTp.clos_val_tp vΓ.toEnv_wf _ vB using 1
      . autosubst
      . autosubst; apply EqTp.refl_tp A
    )⟩
  | ~q(.app $B $f $a) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($a)
    let ⟨vA, vApost⟩ ← synthTm q($vΓ) q($k) q($a)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($l) q($B)
    let fwf ← checkTm q($vΓ) q(max $k $l)
      q(.pi $k $l $vA (.of_expr ($vΓ).toEnv ($vΓ).toLvls $B)) q($f)
    let ⟨va, vaeq⟩ ← evalTmId q($vΓ) q($a)
    let ⟨vBa, vBaeq⟩ ← evalTp q($va :: ($vΓ).toEnv) q($k :: ($vΓ).toLvls) q($B)
    return ⟨vBa, q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, a⟩ := $vApost vΓ
      have B := $Bwf <| vΓ.snoc vA
      have f := $fwf vΓ <| ValEqTp.pi vA <|
        ClosEqTp.clos_tp vΓ.toEnv_wf vΓ.toLvls_eq
          (by convert EqTp.refl_tp a.wf_tp using 1; autosubst) B
      have va := $vaeq vΓ a
      have := vΓ.toEnv_wf.snoc va.wf_tm.wf_tp (by convert va using 1; autosubst)
      refine ⟨_, $vBaeq this (by simp [vΓ.toLvls_eq]) B, ?_⟩
      convert WfTm.app B (autosubst% f) a using 1 <;> simp +zetaDelta only [autosubst]
    )⟩
  | ~q(.pair $B $f $s) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($f)
    let ⟨k', _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($s)
    let lmax ← equateNat q($l) q(max $k $k')
    let ⟨vA, fA⟩ ← synthTm q($vΓ) q($k) q($f)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($k') q($B)
    let ⟨vf, vfpost⟩ ← evalTmId q($vΓ) q($f)
    let ⟨vBf, vBfpost⟩ ← evalTp q($vf :: ($vΓ).toEnv) q($k :: ($vΓ).toLvls) q($B)
    let swf ← checkTm q($vΓ) q($k') q($vBf) q($s)
    return ⟨q(.sigma $k $k' $vA (.of_expr ($vΓ).toEnv ($vΓ).toLvls $B)), q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      have ⟨_, vA, f⟩ := $fA vΓ
      have B := $Bwf <| vΓ.snoc vA
      have vf := $vfpost vΓ f
      have vBf := $vBfpost (vΓ.toEnv_wf.snoc f.wf_tp (by convert vf using 1; autosubst))
        (by simp [vΓ.toLvls_eq]) B
      have s := $swf vΓ vBf
      have := ValEqTp.sigma vA <|
        ClosEqTp.clos_tp vΓ.toEnv_wf vΓ.toLvls_eq
          (by convert EqTp.refl_tp vA.wf_tp using 1; autosubst) B
      refine ⟨_, this, ?_⟩
      simp +zetaDelta only [autosubst]
      apply WfTm.pair B f s
    )⟩
  | ~q(.fst $A $B $p) => do
    let ⟨k', _⟩ ← evalSynthLvlFast q($l :: ($vΓ).toLvls) q($B)
    let Awf ← checkTp q($vΓ) q($l) q($A)
    let ⟨vA, vApost⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $l) :: $vΓ) q($k') q($B)
    let pwf ← checkTm q($vΓ) q(max $l $k')
      q(.sigma $l $k' $vA (.of_expr ($vΓ).toEnv ($vΓ).toLvls $B)) q($p)
    return ⟨vA, q(by as_aux_lemma =>
      introv vΓ
      have A := $Awf vΓ
      have vA := $vApost vΓ A
      have B := $Bwf <| vΓ.snoc vA
      have p := $pwf vΓ <| ValEqTp.sigma vA <|
        ClosEqTp.clos_tp vΓ.toEnv_wf vΓ.toLvls_eq
          (by convert EqTp.refl_tp vA.wf_tp using 1; autosubst) B
      refine ⟨_, vA, ?_⟩
      simp +zetaDelta only [autosubst] at p ⊢
      apply WfTm.fst B p
    )⟩
  | ~q(.snd $A $B $p) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($A)
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vApost⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($l) q($B)
    let pwf ← checkTm q($vΓ) q(max $k $l)
      q(.sigma $k $l $vA (.of_expr ($vΓ).toEnv ($vΓ).toLvls $B)) q($p)
    let ⟨vp, vppost⟩ ← evalTmId q($vΓ) q($p)
    let ⟨vf, vfpost⟩ ← evalFst q($vp)
    let ⟨vBf, vBfpost⟩ ← evalTp q($vf :: ($vΓ).toEnv) q($k :: ($vΓ).toLvls) q($B)
    return ⟨vBf, q(by as_aux_lemma =>
      introv vΓ
      have A := $Awf vΓ
      have vA := $vApost vΓ A
      have B := $Bwf <| vΓ.snoc vA
      have p := $pwf vΓ <| ValEqTp.sigma vA <|
        ClosEqTp.clos_tp vΓ.toEnv_wf vΓ.toLvls_eq
          (by convert EqTp.refl_tp vA.wf_tp using 1; autosubst) B
      have vp := $vppost vΓ p
      have vf := $vfpost (by convert B using 1; autosubst) vp
      have vBf := $vBfpost (vΓ.toEnv_wf.snoc vf.wf_tm.wf_tp (by convert vf using 1; autosubst))
        (by simp [vΓ.toLvls_eq]) B
      refine ⟨_, vBf, ?_⟩
      simp +zetaDelta only [autosubst] at p ⊢
      apply WfTm.snd B p
    )⟩
  | ~q(.refl $a) => do
    let ⟨vA, vApost⟩ ← synthTm q($vΓ) q($l) q($a)
    let ⟨va, vapost⟩ ← evalTmId q($vΓ) q($a)
    return ⟨q(.Id $l $vA $va $va), q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, a⟩ := $vApost vΓ
      have va := $vapost vΓ a
      refine ⟨_, ValEqTp.Id vA va va, WfTm.refl a⟩
    )⟩
  | ~q(.idRec $a $M $r $b $h) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($a)
    let ⟨vA, vApost⟩ ← synthTm q($vΓ) q($k) q($a)
    let ⟨va, vapost⟩ ← evalTmId q($vΓ) q($a)
    let Mwf ← checkTp
      q((.Id $k $vA $va (.neut (.bvar ($vΓ).length) $vA), $k) :: ($vA, $k) :: $vΓ) q($l) q($M)
    let ⟨vMa, vMapost⟩ ← evalTp q((.refl $k $va) :: $va :: ($vΓ).toEnv)
      q($k :: $k :: ($vΓ).toLvls) q($M)
    let rwf ← checkTm q($vΓ) q($l) q($vMa) q($r)
    let bwf ← checkTm q($vΓ) q($k) q($vA) q($b)
    let ⟨vb, vbpost⟩ ← evalTmId q($vΓ) q($b)
    let hwf ← checkTm q($vΓ) q($k) q(.Id $k $vA $va $vb) q($h)
    let ⟨vh, vhpost⟩ ← evalTmId q($vΓ) q($h)
    let ⟨vMb, vMbpost⟩ ← evalTp q($vh :: $vb :: ($vΓ).toEnv) q($k :: $k :: ($vΓ).toLvls) q($M)
    return ⟨q($vMb), q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, a⟩ := $vApost vΓ
      have va := $vapost vΓ a
      have := ValEqTp.Id_bvar vA va
      rw [← vΓ.length_eq] at this
      have M := $Mwf (vΓ.snoc vA |>.snoc this)
      have := vΓ.toEnv_wf
        |>.snoc a.wf_tp (autosubst% va)
        |>.snoc (WfTp.Id_bvar a) (autosubst% ValEqTm.refl va)
      have vMa := $vMapost this (by simp [vΓ.toLvls_eq]) M
      have r := $rwf vΓ vMa
      have b := $bwf vΓ vA
      have vb := $vbpost vΓ b
      have h := $hwf vΓ (ValEqTp.Id vA va vb)
      have vh := $vhpost vΓ h
      have := vΓ.toEnv_wf
        |>.snoc a.wf_tp (autosubst% vb)
        |>.snoc (WfTp.Id_bvar a) (autosubst% vh)
      have vMb := $vMbpost this (by simp [vΓ.toLvls_eq]) M
      refine ⟨_, vMb, .idRec M r h⟩
    )⟩
  | ~q(.code $A) => do
    let rec predNatEq (n : Q(Nat)) : Lean.MetaM (Option ((k : Q(Nat)) × Q($n = $k + 1))) := do
      match n with
      | ~q(Nat.succ $k) => return some ⟨k, q(rfl)⟩
      | ~q($k + 1) => return some ⟨k, q(rfl)⟩
      | ~q(max $a $b) =>
        let some ⟨a', ha⟩ ← predNatEq a | return none
        let some ⟨b', hb⟩ ← predNatEq b | return none
        let ⟨r, hr⟩ ← simplifyNat q(max $a' $b')
        have h : Q(max $a $b = $r + 1) :=
          q((congrArg₂ max $ha $hb).trans
            ((Nat.succ_max_succ $a' $b').trans (congrArg (· + 1) $hr)))
        return some ⟨r, h⟩
      | _ =>
        if !n.hasFVar then
          if let some (k + 1) ← Lean.Meta.evalNat (← Lean.Meta.whnf n) then
            let kE : Q(Nat) := Lean.mkNatLit k
            let h ← Lean.Meta.mkEqRefl n
            return some ⟨kE, h⟩
        let n' : Q(Nat) ← Lean.Meta.withReducible (Lean.Meta.whnf n)
        match n' with
        | ~q(Nat.succ $k) =>
          have : $n' =Q $n := .unsafeIntro
          return some ⟨k, q(rfl)⟩
        | _ => return none
    let some ⟨k, lk⟩ ← predNatEq l
      | throwError "expected _+1, got{Lean.indentExpr l}"
    let ⟨uMax, huMax⟩ ← getAxiomsUMaxEq E
    let lmax ← ltNat q($k) uMax
    let Awf ← checkTp q($vΓ) q($k) q($A)
    return ⟨q(.univ $k), q(fun vΓ =>
      ($lk).symm ▸ ⟨_, ValEqTp.univ vΓ.wf_ctx (($huMax).symm ▸ $lmax),
        WfTm.code (($huMax).symm ▸ $lmax) ($Awf vΓ)⟩)⟩
  | t =>
    throwError "expected a term, got{Lean.indentExpr t}"
end

end SynthLean
