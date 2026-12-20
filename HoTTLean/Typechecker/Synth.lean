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

/-- Decode a closed `Lean.Name` expression without `evalExpr`. -/
partial def decodeNameExpr? (e : Lean.Expr) (fuel : Nat := 32) :
    Lean.MetaM (Option Lean.Name) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    if e.isConstOf ``Lean.Name.anonymous then
      return some .anonymous
    if e.isAppOfArity ``Lean.Name.mkStr 2 || e.isAppOfArity ``Lean.Name.str 2 then
      let args := e.getAppArgs
      let some p ← decodeNameExpr? args[0]! fuel | return none
      let sE ← Lean.Meta.whnf args[1]!
      let .lit (.strVal s) := sE | return none
      return some (.str p s)
    if e.isAppOfArity ``Lean.Name.mkNum 2 || e.isAppOfArity ``Lean.Name.num 2 then
      let args := e.getAppArgs
      let some p ← decodeNameExpr? args[0]! fuel | return none
      let nE ← Lean.Meta.whnf args[1]!
      let n? ← if nE.isConstOf ``Nat.zero then pure (some 0)
        else Lean.Meta.getNatValue? nE
      let some n := n? | return none
      return some (.num p n)
    if let some e' ← Lean.Meta.unfoldDefinition? e then
      return ← decodeNameExpr? e' fuel
    let e' ← Lean.Meta.whnfCore e
    if e' != e then
      return ← decodeNameExpr? e' fuel
    return none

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
    match ← decodeNameExpr? cur with
    | some base => return some (base, acc)
    | none => return none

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

/-- Peel a `Lean.Name.mkNum` or `Lean.Name.num` application into `(prefix, num)`. -/
private def peelNumPair (e : Q(Lean.Name)) : Option (Q(Lean.Name) × Q(Nat)) :=
  if e.isAppOfArity ``Lean.Name.mkNum 2 || e.isAppOfArity ``Lean.Name.num 2 then
    let args := e.getAppArgs
    some (args[0]!, args[1]!)
  else none

private def normalizeNameHead (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``Lean.Name.mkNum 2 then
    let args := e.getAppArgs
    Lean.mkApp2 (.const ``Lean.Name.num []) args[0]! args[1]!
  else e

private theorem name_num_inj_left {p p' : Lean.Name} {n n' : Nat}
    (h : p.num n = p'.num n') : p = p' :=
  (Lean.Name.num.inj h).1

private theorem name_num_inj_right {p p' : Lean.Name} {n n' : Nat}
    (h : p.num n = p'.num n') : n = n' :=
  (Lean.Name.num.inj h).2

private theorem name_num_ne_left {p p' : Lean.Name} {n n' : Nat}
    (h : p ≠ p') : p.num n ≠ p'.num n' :=
  fun he => h (Lean.Name.num.inj he).1

private theorem name_num_ne_right {p p' : Lean.Name} {n n' : Nat}
    (h : n ≠ n') : p.num n ≠ p'.num n' :=
  fun he => h (Lean.Name.num.inj he).2

private theorem name_num_ne_of_not_isNum {p : Lean.Name} {n : Nat} {b : Lean.Name}
    (h : b.isNum = false) : p.num n ≠ b := by
  intro he; cases he; simp [Lean.Name.isNum] at h

private theorem name_not_isNum_ne_num {a : Lean.Name} {p : Lean.Name} {n : Nat}
    (h : a.isNum = false) : a ≠ p.num n := by
  intro he; cases he; simp [Lean.Name.isNum] at h

private def isNumFalseProof? (b : Q(Lean.Name)) :
    Lean.MetaM (Option Q(($b).isNum = false)) := do
  let mayReduce :=
    b.isAppOf ``Lean.Name.str || b.isConstOf ``Lean.Name.anonymous ||
    b.isAppOf ``Lean.Name.mkStr1 || b.isAppOf ``Lean.Name.mkStr2 ||
    b.isAppOf ``Lean.Name.mkStr3 || b.isAppOf ``Lean.Name.mkStr4 ||
    b.isAppOf ``Lean.Name.mkStr5 || b.isAppOf ``Lean.Name.mkStr6 ||
    b.isAppOf ``Lean.Name.mkStr7 || b.isAppOf ``Lean.Name.mkStr8 ||
    (!b.hasFVar && !hasMaxNode b)
  if !mayReduce then return none
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  try
    let v : Q(Bool) ← Lean.Meta.whnf q(($b).isNum)
    if v.isConstOf ``Bool.false then
      let pf ← Lean.Meta.mkEqRefl q(($b).isNum)
      if !pf.hasSorry && !pf.hasMVar then
        return some pf
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return none
  catch _ =>
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return none

/-- Prove `c' = c` structurally without unfolding `Nat.max`. -/
private partial def proveNameEqM? (c' c : Q(Lean.Name)) :
    TypecheckerM (Option Q($c' = $c)) := do
  let key : Lean.ExprStructEq × Lean.ExprStructEq := (⟨c'⟩, ⟨c⟩)
  if let some res := (← get).proveNameEq?[key]? then return res
  eventually (fun res =>
    modify fun st => { st with proveNameEq? := st.proveNameEq?.insert key res }) do
    let c'r ← reduceNameProj c'
    let cr ← reduceNameProj c
    have : $c'r =Q $c' := .unsafeIntro
    have : $cr =Q $c := .unsafeIntro
    if c'r == cr then
      return some (← Lean.Meta.mkEqRefl c'r)
    if ← Lean.Meta.withReducible (Lean.Meta.isDefEq c'r cr) then
      return some (← Lean.Meta.mkEqRefl c'r)
    if let (some (p', n'), some (p, n)) := (peelNumPair c'r, peelNumPair cr) then
      if let some hp ← proveNameEqM? p' p then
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

private def proveNameEq? (c' c : Q(Lean.Name)) : Lean.MetaM (Option Q($c' = $c)) :=
  TypecheckerM.run (proveNameEqM? c' c)

/-- Prove `A' = A` structurally on `Expr Lean.Name` without unfolding `Nat.max`. -/
private partial def proveExprEqM? (A' A : Q(Expr Lean.Name)) :
    TypecheckerM (Option Q($A' = $A)) := do
  let key : Lean.ExprStructEq × Lean.ExprStructEq := (⟨A'⟩, ⟨A⟩)
  if let some res := (← get).proveExprEq?[key]? then return res
  eventually (fun res =>
    modify fun st => { st with proveExprEq? := st.proveExprEq?.insert key res }) do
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
      if let some hc ← proveNameEqM? c' c then
        if let some hT ← proveExprEqM? T' T then
          return some q(congrArg₂ Expr.ax $hc $hT)
      return none
    | ~q(.pi $A₁ $B₁), ~q(.pi $A₂ $B₂) =>
      if let some hA ← proveExprEqM? A₁ A₂ then
        if let some hB ← proveExprEqM? B₁ B₂ then
          return some q(congrArg₂ Expr.pi $hA $hB)
      return none
    | ~q(.sigma $A₁ $B₁), ~q(.sigma $A₂ $B₂) =>
      if let some hA ← proveExprEqM? A₁ A₂ then
        if let some hB ← proveExprEqM? B₁ B₂ then
          return some q(congrArg₂ Expr.sigma $hA $hB)
      return none
    | ~q(.Id $A₁ $a₁ $b₁), ~q(.Id $A₂ $a₂ $b₂) =>
      if let some hA ← proveExprEqM? A₁ A₂ then
        if let some ha ← proveExprEqM? a₁ a₂ then
          if let some hb ← proveExprEqM? b₁ b₂ then
            return some q(congr (congrArg₂ Expr.Id $hA $ha) $hb)
      return none
    | ~q(.lam $A₁ $b₁), ~q(.lam $A₂ $b₂) =>
      if let some hA ← proveExprEqM? A₁ A₂ then
        if let some hb ← proveExprEqM? b₁ b₂ then
          return some q(congrArg₂ Expr.lam $hA $hb)
      return none
    | ~q(.app $B₁ $f₁ $a₁), ~q(.app $B₂ $f₂ $a₂) =>
      if let some hB ← proveExprEqM? B₁ B₂ then
        if let some hf ← proveExprEqM? f₁ f₂ then
          if let some ha ← proveExprEqM? a₁ a₂ then
            return some q(congr (congrArg₂ Expr.app $hB $hf) $ha)
      return none
    | ~q(.pair $B₁ $f₁ $s₁), ~q(.pair $B₂ $f₂ $s₂) =>
      if let some hB ← proveExprEqM? B₁ B₂ then
        if let some hf ← proveExprEqM? f₁ f₂ then
          if let some hs ← proveExprEqM? s₁ s₂ then
            return some q(congr (congrArg₂ Expr.pair $hB $hf) $hs)
      return none
    | ~q(.fst $A₁ $B₁ $p₁), ~q(.fst $A₂ $B₂ $p₂) =>
      if let some hA ← proveExprEqM? A₁ A₂ then
        if let some hB ← proveExprEqM? B₁ B₂ then
          if let some hp ← proveExprEqM? p₁ p₂ then
            return some q(congr (congrArg₂ Expr.fst $hA $hB) $hp)
      return none
    | ~q(.snd $A₁ $B₁ $p₁), ~q(.snd $A₂ $B₂ $p₂) =>
      if let some hA ← proveExprEqM? A₁ A₂ then
        if let some hB ← proveExprEqM? B₁ B₂ then
          if let some hp ← proveExprEqM? p₁ p₂ then
            return some q(congr (congrArg₂ Expr.snd $hA $hB) $hp)
      return none
    | ~q(.refl $a₁), ~q(.refl $a₂) =>
      if let some ha ← proveExprEqM? a₁ a₂ then
        return some q(congrArg Expr.refl $ha)
      return none
    | ~q(.idRec $a₁ $M₁ $r₁ $b₁ $h₁), ~q(.idRec $a₂ $M₂ $r₂ $b₂ $h₂) =>
      if let some ha ← proveExprEqM? a₁ a₂ then
        if let some hM ← proveExprEqM? M₁ M₂ then
          if let some hr ← proveExprEqM? r₁ r₂ then
            if let some hb ← proveExprEqM? b₁ b₂ then
              if let some hh ← proveExprEqM? h₁ h₂ then
                return some q(congr (congr (congr (congrArg₂ Expr.idRec $ha $hM) $hr) $hb) $hh)
      return none
    | ~q(.el $a₁), ~q(.el $a₂) =>
      if let some ha ← proveExprEqM? a₁ a₂ then
        return some q(congrArg Expr.el $ha)
      return none
    | ~q(.code $A₁), ~q(.code $A₂) =>
      if let some hA ← proveExprEqM? A₁ A₂ then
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
        return ← proveExprEqM? A'u Ar
      if A'r.isAppOfArity ``Expr.ax 3 && Ar.isAppOfArity ``CheckedAx.val 3 then
        let args := Ar.getAppArgs
        let Au : Q(Expr Lean.Name) := Lean.mkAppN (.const ``Expr.ax [])
          #[args[0]!, Lean.mkAppN (.const ``CheckedAx.name []) args,
            Lean.mkAppN (.const ``CheckedAx.tp []) args]
        have : $Au =Q $Ar := .unsafeIntro
        return ← proveExprEqM? A'r Au
      if !(hasMaxNode A'r || hasMaxNode Ar) then
        if ← Lean.Meta.isDefEq A'r Ar then
          return some (← Lean.Meta.mkEqRefl A'r)
      return none

private def proveExprEq? (A' A : Q(Expr Lean.Name)) : Lean.MetaM (Option Q($A' = $A)) :=
  TypecheckerM.run (proveExprEqM? A' A)

/-- Prove `a ≠ b` structurally by peeling `Name.mkNum`/`Name.num` without `simp`. -/
private partial def proveNameNeStruct (a b : Q(Lean.Name)) :
    Lean.MetaM (Option Q($a ≠ $b)) := do
  if a == b then return none
  match peelNumPair a, peelNumPair b with
  | some (p₁, n₁), some (p₂, n₂) =>
    have : $a =Q Lean.Name.num $p₁ $n₁ := .unsafeIntro
    have : $b =Q Lean.Name.num $p₂ $n₂ := .unsafeIntro
    if let some hp ← proveNameNeStruct p₁ p₂ then
      return some q(name_num_ne_left $hp)
    if let some hn ← proveNatNe? n₁ n₂ then
      return some q(name_num_ne_right $hn)
    if !(n₁ == n₂) && countMaxNodes n₁ + countMaxNodes n₂ ≤ 3 &&
        (← proveNatEq? n₁ n₂).isNone then
      let hne? ← try some <$> proveByOmega q($n₁ ≠ $n₂) catch _ => pure none
      if let some hn := hne? then
        return some q(name_num_ne_right $hn)
    return none
  | some (p₁, n₁), none =>
    have : $a =Q Lean.Name.num $p₁ $n₁ := .unsafeIntro
    if let some h ← isNumFalseProof? b then
      return some q(name_num_ne_of_not_isNum $h)
    return none
  | none, some (p₂, n₂) =>
    have : $b =Q Lean.Name.num $p₂ $n₂ := .unsafeIntro
    if let some h ← isNumFalseProof? a then
      return some q(name_not_isNum_ne_num $h)
    return none
  | none, none =>
    if !a.hasFVar && !b.hasFVar && !(hasMaxNode a || hasMaxNode b) then
      let saved ← Lean.saveState
      let savedLog ← Lean.Core.getMessageLog
      try
        let d : Q(Bool) ← Lean.Meta.whnf q(decide ($a = $b))
        if ← Lean.Meta.isDefEq d q(false) then
          let pf : Q(decide ($a = $b) = false) ← Lean.Meta.mkEqRefl q(decide ($a = $b))
          if !pf.hasSorry && !pf.hasMVar then
            return some q(decide_eq_false_iff_not.mp $pf)
        Lean.restoreState saved
        Lean.Core.setMessageLog savedLog
        return none
      catch _ =>
        Lean.restoreState saved
        Lean.Core.setMessageLog savedLog
        return none
    return none

private def proveNameNeM (c' c : Q(Lean.Name)) : TypecheckerM (Option Q($c' ≠ $c)) := do
  let key : Lean.ExprStructEq × Lean.ExprStructEq := (⟨c'⟩, ⟨c⟩)
  if let some res := (← get).proveNameNe[key]? then return res
  eventually (fun res =>
    modify fun st => { st with proveNameNe := st.proveNameNe.insert key res }) do
    let c'r ← reduceNameProj c'
    let cr ← reduceNameProj c
    have : $c'r =Q $c' := .unsafeIntro
    have : $cr =Q $c := .unsafeIntro
    proveNameNeStruct c'r cr

private def proveNameNe (c' c : Q(Lean.Name)) : Lean.MetaM (Option Q($c' ≠ $c)) :=
  TypecheckerM.run (proveNameNeM c' c)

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

private def natExprSize : Lean.Expr → Nat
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
  let lhs := normalizeNameHead lhs
  let rhs := normalizeNameHead rhs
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
            let needsSimp := (ty.find? fun s =>
              s.isConstOf ``Nat.succ || s.isConstOf ``Nat.zero || s.rawNatLit? == some 0).isSome
            if let some [] ← tryRunTactic mvarId do
                if needsSimp then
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
        -- Peel matching heads using `mkCongrFun`/`mkCongrArg`/`mkCongr`
        -- (`normalizeNameHead` handles `Name.mkNum` without running `simp`).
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
          let needsSimp ← mvarId.withContext do
            for decl in ← Lean.getLCtx do
              if decl.isImplementationDetail then continue
              if (decl.type.find? fun s =>
                  s.isConstOf ``Nat.succ || s.isConstOf ``Nat.zero ||
                  s.rawNatLit? == some 0).isSome then
                return true
            return false
          if let some [] ← tryRunTactic mvarId do
              if needsSimp then
                Lean.Elab.Tactic.evalTactic (← `(tactic|
                  try simp only [Nat.add_zero, Nat.succ_eq_add_one] at *))
              Lean.Elab.Tactic.evalTactic (← `(tactic| omega)) then
            return true
      return ← restore
  catch _ =>
    return ← restore
end

/-- Cancel matching trailing `+ k` or `Nat.succ` constructors on a `Nat` equality hypothesis. -/
private partial def cancelNatEqHyp (a b pf : Lean.Expr) :
    Lean.Expr × Lean.Expr × Lean.Expr :=
  if a.isAppOfArity ``Nat.succ 1 && b.isAppOfArity ``Nat.succ 1 then
    let a0 := a.appArg!
    let b0 := b.appArg!
    let pf' := Lean.mkApp3 (.const ``Nat.succ.inj []) a0 b0 pf
    cancelNatEqHyp a0 b0 pf'
  else if ((a.isAppOfArity ``HAdd.hAdd 6 && b.isAppOfArity ``HAdd.hAdd 6) ||
      (a.isAppOfArity ``Nat.add 2 && b.isAppOfArity ``Nat.add 2)) &&
      isNatBinPure a && isNatBinPure b then
    let argsA := a.getAppArgs
    let argsB := b.getAppArgs
    if argsA.size == argsB.size then
      let ka := argsA[argsA.size - 1]!
      let kb := argsB[argsB.size - 1]!
      if ka == kb then
        let a0 := argsA[argsA.size - 2]!
        let b0 := argsB[argsB.size - 2]!
        let pf' := Lean.mkApp4 (.const ``Nat.add_right_cancel []) a0 ka b0 pf
        cancelNatEqHyp a0 b0 pf'
      else (a, b, pf)
    else (a, b, pf)
  else (a, b, pf)

/-- Peel matching `Lean.Name.mkNum`/`Lean.Name.num` layers from an equality `h : c' = c`,
returning the base equality and all numeric-component equalities (with matching trailing
`Nat.succ`/`+ k` cancelled structurally). -/
private partial def peelNameEqHyps (c' c : Q(Lean.Name)) (h : Lean.Expr)
    (acc : Array (Lean.Expr × Lean.Expr)) :
    Lean.MetaM (Option (Q(Lean.Name) × Q(Lean.Name) × Lean.Expr) ×
      Array (Lean.Expr × Lean.Expr)) := do
  match peelNumPair c', peelNumPair c with
  | some (p', n'), some (p, n) =>
    let hp := Lean.mkApp5 (.const ``name_num_inj_left []) p' p n' n h
    let hnRaw := Lean.mkApp5 (.const ``name_num_inj_right []) p' p n' n h
    let (n'c, nc, hn) := cancelNatEqHyp n' n hnRaw
    let eqTy ← Lean.Meta.mkEq n'c nc
    let acc := if n'c == nc then acc else acc.push (eqTy, hn)
    peelNameEqHyps p' p hp acc
  | _, _ =>
    let base? := if c' == c then none else some (c', c, h)
    return (base?, acc)

/-- Inner `MetaM` worker for `proveCompatEqM`, keeping `saveState`/`MessageLog` rollback local. -/
private def proveCompatEqGo (c'r cr : Q(Lean.Name))
    (A'r Ar : Q(Expr Lean.Name)) (l'r lr : Q(Nat)) :
    Lean.MetaM (Option Lean.Expr) := do
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  let restore : Lean.MetaM (Option Lean.Expr) := do
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return none
  try
    let goalTy : Q(Prop) := q($A'r = $Ar ∧ $l'r = $lr)
    let cEqTy : Q(Prop) := q($c'r = $cr)
    let pf? ← Lean.Meta.withLocalDeclD `h cEqTy fun h => do
      let (base?, natHyps) ← peelNameEqHyps c'r cr h #[]
      -- If any numeric component is provably unequal, close immediately with `False.elim`.
      for (hty, hpf) in natHyps do
        if let some (_, x, y) := hty.eq? then
          if let some hne ← proveNatNe? x y then
            let body := Lean.mkApp2 (.const ``False.elim [.zero]) goalTy (Lean.mkApp hne hpf)
            return some (← Lean.Meta.mkLambdaFVars #[h] body)
      -- Collect remaining non-trivial peeled hypotheses as fresh local decls.
      let mut hyps : Array (Lean.Expr × Lean.Expr) := #[]
      if let some (b', b, hb) := base? then
        if let some hne ← proveNameNeStruct b' b then
          let body := Lean.mkApp2 (.const ``False.elim [.zero]) goalTy (Lean.mkApp hne hb)
          return some (← Lean.Meta.mkLambdaFVars #[h] body)
        let bEqTy ← Lean.Meta.mkEq b' b
        hyps := hyps.push (bEqTy, hb)
      hyps := hyps ++ natHyps
      let decls : Array (Lean.Name × (Array Lean.Expr → Lean.MetaM Lean.Expr)) :=
        hyps.mapIdx fun i (hty, _) => (Lean.Name.mkSimple s!"_hc{i}", fun _ => pure hty)
      let hypPfs := hyps.map (·.2)
      Lean.Meta.withLocalDeclsD decls fun hVars => do
        let mvar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar goalTy
        let some g2 ← eliminateEqHyps mvar.mvarId! | return none
        let closed ← do
          if ← proveCompatGoal g2 then pure true
          else
            let maxNodes ← g2.withContext do
              ctxMaxNodes (← Lean.instantiateMVars (← g2.getType))
            if maxNodes ≤ 6 then
              let needsSimp ← g2.withContext do
                for decl in ← Lean.getLCtx do
                  if decl.isImplementationDetail then continue
                  if (decl.type.find? fun s =>
                      s.isConstOf ``Nat.succ || s.isConstOf ``Nat.zero ||
                      s.rawNatLit? == some 0).isSome then
                    return true
                return false
              match ← tryRunTactic g2 do
                  if needsSimp then
                    Lean.Elab.Tactic.evalTactic (← `(tactic|
                      try simp only [Nat.add_zero, Nat.succ_eq_add_one] at *))
                  Lean.Elab.Tactic.evalTactic (← `(tactic| exfalso; omega)) with
              | some [] => pure true
              | _ => pure false
            else pure false
        if !closed then return none
        let body ← Lean.instantiateMVars mvar
        if body.hasSorry || body.hasMVar then return none
        let bodyLam ← Lean.Meta.mkLambdaFVars hVars body
        let bodyApp := Lean.mkAppN bodyLam hypPfs
        let full ← Lean.Meta.mkLambdaFVars #[h] bodyApp
        if full.hasSorry || full.hasMVar then return none
        return some full
    match pf? with
    | some pf => return some pf
    | none => return ← restore
  catch _ => return ← restore

/-- Prove `c' = c → A' = A ∧ l' = l` by reducing `CheckedAx` projections, structurally peeling
`Name.mkNum` equalities, eliminating fvar equalities, and closing remaining goals via
structural congruence + `assumption` / `omega` without `simp` blowup. -/
def proveCompatEqM (c' c : Q(Lean.Name))
    (A' A : Q(Expr Lean.Name)) (l' l : Q(Nat)) (skipNe : Bool := false) :
    TypecheckerM (Option Q($c' = $c → $A' = $A ∧ $l' = $l)) := do
  let key :
      Lean.ExprStructEq × Lean.ExprStructEq × Lean.ExprStructEq ×
      Lean.ExprStructEq × Lean.ExprStructEq × Lean.ExprStructEq :=
    (⟨c'⟩, ⟨c⟩, ⟨A'⟩, ⟨A⟩, ⟨l'⟩, ⟨l⟩)
  if let some res := (← get).proveCompatEq[key]? then return res
  eventually (fun res =>
    if res.isSome || !skipNe then
      modify fun st => { st with proveCompatEq := st.proveCompatEq.insert key res }
    else pure ()) do
    let c'r ← reduceNameProj c'
    let cr ← reduceNameProj c
    have : $c'r =Q $c' := .unsafeIntro
    have : $cr =Q $c := .unsafeIntro
    if !skipNe then
      if let some hne ← proveNameNeM c'r cr then
        return some q(fun h => False.elim ($hne h))
    let A'r : Q(Expr Lean.Name) := match ← reduceAxProj? A' with | some x => x | none => A'
    let Ar : Q(Expr Lean.Name) := match ← reduceAxProj? A with | some x => x | none => A
    let l'r : Q(Nat) := match ← reduceAxProj? l' with | some x => x | none => l'
    let lr : Q(Nat) := match ← reduceAxProj? l with | some x => x | none => l
    proveCompatEqGo c'r cr A'r Ar l'r lr

def proveCompatEq (c' c : Q(Lean.Name))
    (A' A : Q(Expr Lean.Name)) (l' l : Q(Nat)) :
    Lean.MetaM (Option Q($c' = $c → $A' = $A ∧ $l' = $l)) :=
  TypecheckerM.run (proveCompatEqM c' c A' A l' l)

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

partial def lookupAxiomM (E : Q(Axioms Lean.Name)) (c : Q(Lean.Name)) : TypecheckerM
    ((A : Q(Expr Lean.Name)) × (l : Q(Nat)) × Q(∃ h, $E $c = some ⟨($A, $l), h⟩) ⊕
      Q($E $c = none)) := do
  let key : Lean.ExprStructEq × Lean.ExprStructEq := (⟨E⟩, ⟨c⟩)
  if let some hit := (← get).lookupAxiom[key]? then
    match hit with
    | .inl (A, l, pf) => return .inl ⟨A, l, pf⟩
    | .inr pf => return .inr pf
  eventually (fun res =>
    let entry := match res with
      | .inl ⟨A, l, pf⟩ => Sum.inl (A, l, pf)
      | .inr pf => Sum.inr pf
    modify fun st => { st with lookupAxiom := st.lookupAxiom.insert key entry }) do
    match viewAxioms E with
    | .empty _ _ =>
      return .inr q(rfl)
    | .withUMax E' _ _ =>
      return ← lookupAxiomM E' c
    | .snoc E' l c' A A_cl _ =>
      if let some hname ← proveNameEqM? q($c') q($c) then
        let hget : Q((Axioms.snoc $E' $l $c' $A $A_cl) $c' = some ⟨($A, $l), $A_cl⟩) :=
          q(Axioms.snoc_get $E' $l $c' $A $A_cl)
        return Sum.inl ⟨q($A), q($l), q(⟨$A_cl, ($hname) ▸ $hget⟩)⟩
      if let some hne ← proveNameNeM q($c') q($c) then
        match ← lookupAxiomM q($E') q($c) with
        | .inl ⟨A_hit, l_hit, h⟩ =>
          let hpf :
              Q(∃ h, (Axioms.snoc $E' $l $c' $A $A_cl) $c = some ⟨($A_hit, $l_hit), h⟩) :=
            q(Exists.elim $h fun hcl heq =>
              ⟨hcl, (ite_eq_right ($hne).symm).trans heq⟩)
          return .inl ⟨A_hit, l_hit, hpf⟩
        | .inr h =>
          let hpf : Q((Axioms.snoc $E' $l $c' $A $A_cl) $c = none) :=
            q((ite_eq_right ($hne).symm).trans $h)
          return .inr hpf
      -- Fallback for incomparable symbolic instantiations of the same polymorphic schema
      -- (e.g. `sorryAx u` vs `sorryAx v`): split on `c = c'`.
      match ← lookupAxiomM q($E') q($c) with
      | .inl ⟨A_hit, l_hit, h⟩ =>
        if let some hcompat ←
            proveCompatEqM q($c') q($c) q($A) q($A_hit) q($l) q($l_hit) (skipNe := true) then
          let hpf :
              Q(∃ h, (Axioms.snoc $E' $l $c' $A $A_cl) $c = some ⟨($A_hit, $l_hit), h⟩) :=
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
        match ← lookupAxiomM E' c with
        | .inl ⟨A, l, h⟩ => return .inl ⟨A, l, q($h)⟩
        | .inr h => return .inr q($h)
      throwError "unsupported axiom environment{Lean.indentExpr E}"

def lookupAxiom (E : Q(Axioms Lean.Name)) (c : Q(Lean.Name)) : Lean.MetaM
    ((A : Q(Expr Lean.Name)) × (l : Q(Nat)) × Q(∃ h, $E $c = some ⟨($A, $l), h⟩) ⊕
      Q($E $c = none)) :=
  TypecheckerM.run (lookupAxiomM E c)

/-- Reduce `E.uMax` structurally without unfolding `max`. -/
partial def getAxiomsUMaxEqM (E : Q(Axioms Lean.Name)) :
    TypecheckerM ((u : Q(Nat)) × Q(($E).uMax = $u)) := do
  let key : Lean.ExprStructEq := ⟨E⟩
  if let some (u, pf) := (← get).getAxiomsUMaxEq[key]? then return ⟨u, pf⟩
  eventually (fun res =>
    modify fun st => { st with getAxiomsUMaxEq := st.getAxiomsUMaxEq.insert key (res.1, res.2) }) do
    match viewAxioms E with
    | .empty u _ =>
      return ⟨u, q(rfl)⟩
    | .snoc E' _ _ _ _ _ =>
      return ← getAxiomsUMaxEqM E'
    | .withUMax E' u _ =>
      let ⟨u', hu'⟩ ← getAxiomsUMaxEqM E'
      let ⟨r, hr⟩ ← simplifyNatM q(max $u' $u)
      return ⟨r, q((congrArg (fun x => max x $u) $hu').trans $hr)⟩
    | .other =>
      if E.isAppOfArity ``CheckedAx.snocAxioms 3 then
        let E' : Q(Axioms Lean.Name) ← Lean.Meta.unfoldDefinition E
        have : $E' =Q $E := .unsafeIntro
        let ⟨u, hu⟩ ← getAxiomsUMaxEqM E'
        return ⟨u, q($hu)⟩
      return ⟨q(($E).uMax), q(rfl)⟩

def getAxiomsUMaxEq (E : Q(Axioms Lean.Name)) :
    Lean.MetaM ((u : Q(Nat)) × Q(($E).uMax = $u)) :=
  TypecheckerM.run (getAxiomsUMaxEqM E)

partial def checkAxiomsLeM (E E' : Q(Axioms Lean.Name)) : TypecheckerM Q($E ≤ $E') := do
  let key : Lean.ExprStructEq × Lean.ExprStructEq := (⟨E⟩, ⟨E'⟩)
  if let some pf := (← get).checkAxiomsLe[key]? then return pf
  eventually (fun pf =>
    modify fun st => { st with checkAxiomsLe := st.checkAxiomsLe.insert key pf }) do
    match viewAxioms E with
    | .empty u _ =>
      let ⟨u', hu'⟩ ← getAxiomsUMaxEqM E'
      let hu ← leNatM q($u) u'
      return q(Axioms.empty_le $E' (($hu').symm ▸ $hu))
    | .withUMax E₀ u _ =>
      let le ← checkAxiomsLeM q($E₀) q($E')
      let ⟨u', hu'⟩ ← getAxiomsUMaxEqM E'
      let hu ← leNatM q($u) u'
      return q(⟨Nat.max_le.mpr ⟨($le).1, ($hu').symm ▸ $hu⟩, ($le).2⟩)
    | .snoc E₀ l' c' A' A_cl _ =>
      let le ← checkAxiomsLeM q($E₀) q($E')
      let .inl ⟨A, l, En⟩ ← lookupAxiomM q($E') q($c')
        | throwError "could not prove that '{c'}' is contained in{Lean.indentExpr E'}"
      let some hA ← proveExprEqM? q($A) q($A')
        | throwError "type mismatch for axiom '{c'}':{Lean.indentExpr A}\nvs{Lean.indentExpr A'}"
      let lr : Q(Nat) := match ← reduceAxProj? l with | some x => x | none => l
      let l'r : Q(Nat) := match ← reduceAxProj? l' with | some x => x | none => l'
      let hl : Q($l = $l') ← equateNatM q($lr) q($l'r)
      return q(
        let ⟨_, h⟩ := $En
        Axioms.snoc_le $le $l' $c' $A' $A_cl
          (h.trans (congrArg some (Subtype.ext (Prod.ext $hA $hl)))))
    | .other =>
      if E.isAppOfArity ``CheckedAx.snocAxioms 3 then
        let E ← Lean.Meta.unfoldDefinition E
        return ← checkAxiomsLeM E E'
      throwError "could not prove\
          {Lean.indentExpr E |>.nest 2}\
        {Lean.indentD "≤"}\
          {Lean.indentExpr E' |>.nest 2}"

def checkAxiomsLe (E E' : Q(Axioms Lean.Name)) : Lean.MetaM Q($E ≤ $E') :=
  TypecheckerM.run (checkAxiomsLeM E E')

/-- Extract the `.l` field of a `CheckedDef` or `CheckedAx` without unfolding `max`. -/
private def projDefOrAxLvlM (e : Q(Nat)) (_obj : Lean.Expr) :
    TypecheckerM ((r : Q(Nat)) × Q($e = $r)) := do
  match ← reduceAxProj? e with
  | some lRaw =>
    have lRaw : Q(Nat) := lRaw
    have : $lRaw =Q $e := .unsafeIntro
    let ⟨r, hr⟩ ← simplifyNatM lRaw
    return ⟨r, hr⟩
  | none =>
    simplifyNatM e

/-- Synthesize the universe level of an expression given the context levels,
handling `CheckedDef.val` and `CheckedAx.val` in O(1) without unfolding their bodies. -/
partial def evalSynthLvlFastM (lvls : Q(List Nat)) (e' : Q(Expr Lean.Name)) :
    TypecheckerM ((l : Q(Nat)) × Q(synthLvl.go $lvls $e' = $l)) := do
  let key := (⟨lvls⟩, ⟨e'⟩)
  if let some (l, pf) := (← get).evalSynthLvlFast[key]? then return ⟨l, pf⟩
  eventually (fun ⟨l, pf⟩ =>
    modify fun st => { st with evalSynthLvlFast := st.evalSynthLvlFast.insert key (l, pf) }) do
  match e' with
  | ~q(@CheckedDef.val _ $E' $defn) =>
    let ⟨l, hl⟩ ← projDefOrAxLvlM q(($defn).l) defn
    return ⟨l, q(((synthLvl_go_of_isClosed ($defn).val ($defn).wf_val.isClosed $lvls).trans
      ($defn).wf_val.lvl_eq_synthLvl.symm).trans $hl)⟩
  | ~q(CheckedAx.val $ax) =>
    let ⟨l, hl⟩ ← projDefOrAxLvlM q(($ax).l) ax
    return ⟨l, q(((synthLvl_go_of_isClosed ($ax).val ($ax).wf_val.isClosed $lvls).trans
      ($ax).wf_val.lvl_eq_synthLvl.symm).trans $hl)⟩
  | ~q(.ax _ $A) =>
    let ⟨l, hl⟩ ← evalSynthLvlFastM lvls A
    return ⟨l, hl⟩
  | ~q(.bvar $i) =>
    let ⟨r, hr⟩ ← evalNatListGetDM lvls i
    return ⟨r, hr⟩
  | ~q(.pi $A $B) | ~q(.sigma $A $B) =>
    let ⟨k, hk⟩ ← evalSynthLvlFastM lvls A
    let ⟨k', hk'⟩ ← evalSynthLvlFastM q($k :: $lvls) B
    let ⟨l, hl⟩ ← simplifyNatM q(max $k $k')
    return ⟨l, q((congrArg₂ max $hk
      ((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hk')).trans $hl)⟩
  | ~q(.Id $A _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFastM lvls A
    return ⟨l, hl⟩
  | ~q(.lam $A $b) =>
    let ⟨k, hk⟩ ← evalSynthLvlFastM lvls A
    let ⟨k', hk'⟩ ← evalSynthLvlFastM q($k :: $lvls) b
    let ⟨l, hl⟩ ← simplifyNatM q(max $k $k')
    return ⟨l, q((congrArg₂ max $hk
      ((congrArg (fun x => synthLvl.go (x :: $lvls) $b) $hk).trans $hk')).trans $hl)⟩
  | ~q(.app $B _ $a) =>
    let ⟨k, hk⟩ ← evalSynthLvlFastM lvls a
    let ⟨l, hl⟩ ← evalSynthLvlFastM q($k :: $lvls) B
    return ⟨l, q((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hl)⟩
  | ~q(.pair _ $t $u) =>
    let ⟨k, hk⟩ ← evalSynthLvlFastM lvls t
    let ⟨k', hk'⟩ ← evalSynthLvlFastM lvls u
    let ⟨l, hl⟩ ← simplifyNatM q(max $k $k')
    return ⟨l, q((congrArg₂ max $hk $hk').trans $hl)⟩
  | ~q(.fst $A _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFastM lvls A
    return ⟨l, hl⟩
  | ~q(.snd $A $B _) =>
    let ⟨k, hk⟩ ← evalSynthLvlFastM lvls A
    let ⟨l, hl⟩ ← evalSynthLvlFastM q($k :: $lvls) B
    return ⟨l, q((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hl)⟩
  | ~q(.refl $t) =>
    let ⟨l, hl⟩ ← evalSynthLvlFastM lvls t
    return ⟨l, hl⟩
  | ~q(.idRec _ _ $r _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFastM lvls r
    return ⟨l, hl⟩
  | ~q(.univ $n) =>
    let ⟨l, hl⟩ ← simplifyNatM q($n + 1)
    return ⟨l, hl⟩
  | ~q(.el $a) =>
    let ⟨k, hk⟩ ← evalSynthLvlFastM lvls a
    let ⟨l, hl⟩ ← simplifyNatM q($k - 1)
    return ⟨l, q((congrArg (· - 1) $hk).trans $hl)⟩
  | ~q(.code $A) =>
    let ⟨k, hk⟩ ← evalSynthLvlFastM lvls A
    let ⟨l, hl⟩ ← simplifyNatM q($k + 1)
    return ⟨l, q((congrArg (· + 1) $hk).trans $hl)⟩
  | e =>
    let ⟨l, hl⟩ ← simplifyNatM q(synthLvl.go $lvls $e)
    return ⟨l, hl⟩

def evalSynthLvlFast (lvls : Q(List Nat)) (e' : Q(Expr Lean.Name)) :
    Lean.MetaM ((l : Q(Nat)) × Q(synthLvl.go $lvls $e' = $l)) :=
  TypecheckerM.run (evalSynthLvlFastM lvls e')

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

private theorem subst_up_toSb {χ : Type*} (R a : Expr χ) (σ : Nat → Expr χ) :
    (R.subst (Expr.up σ)).subst a.toSb = R.subst (Expr.snoc σ a) := by
  autosubst

private theorem up_apply_zero {χ : Type*} (σ : Nat → Expr χ) :
    Expr.up σ 0 = .bvar 0 := by
  unfold Expr.up; rfl

private theorem up_apply_succ {χ : Type*} (σ : Nat → Expr χ) (n : Nat) :
    Expr.up σ (n + 1) = (σ n).rename Nat.succ := by
  unfold Expr.up; rfl

private theorem rename_of_isClosed {χ : Type*} (ξ : Nat → Nat) {e : Expr χ} (h : e.isClosed) :
    e.rename ξ = e := by
  rw [Expr.rename_eq_subst_ofRen]
  exact Expr.subst_of_isClosed _ h

private theorem rename_add_zero {χ : Type*} (e : Expr χ) : e.rename (· + 0) = e := by
  rw [Expr.rename_eq_subst_ofRen]
  have h : Expr.ofRen χ (· + 0) = Expr.bvar := by funext x; simp [Expr.ofRen]
  rw [h, Expr.subst_bvar]; rfl

private theorem up_iter_lt_step {χ : Type*} (σ : Nat → Expr χ) (i : Nat)
    (h : σ i = .bvar i) : Expr.up σ (i + 1) = .bvar (i + 1) := by
  rw [up_apply_succ, h]; rfl

private theorem up_iter_ge_zero {χ : Type*} (σ : Nat → Expr χ) (n : Nat) :
    σ n = (σ n).rename (· + 0) :=
  (rename_add_zero (σ n)).symm

private theorem up_iter_ge_step {χ : Type*} (σ σ' : Nat → Expr χ) (k n : Nat)
    (h : σ (n + k) = (σ' n).rename (· + k)) :
    Expr.up σ (n + (k + 1)) = (σ' n).rename (· + (k + 1)) := by
  rw [show n + (k + 1) = (n + k) + 1 by omega, up_apply_succ, h,
    Expr.rename_eq_subst_ofRen, Expr.rename_eq_subst_ofRen, Expr.rename_eq_subst_ofRen,
    Expr.subst_subst]
  rfl

private theorem wk_closed_tm_tp {χ : Type*} {E E' : Axioms χ} {Γ : Ctx χ} {l : Nat}
    {t T : Expr χ} (hΓ : WfCtx E Γ) (le : E' ≤ E) (ht : E' ∣ [] ⊢[l] t : T) :
    E ∣ Γ ⊢[l] t : T := by
  induction Γ with
  | nil => exact ht.of_axioms_le le
  | cons _ _ ih =>
    have hB := hΓ.inv_snoc
    have hsub := (ih hB.wf_ctx).subst (WfSb.wk hB)
    rwa [Expr.subst_of_isClosed _ ht.isClosed,
      Expr.subst_of_isClosed _ ht.wf_tp.isClosed] at hsub

private theorem app_spine_step {χ : Type*} {E : Axioms χ} {Γ Δ : Ctx χ}
    {f a A R B : Expr χ} {σ : Nat → Expr χ} {k l l' : Nat}
    (hmax : l' = max k l)
    (hf : E ∣ Γ ⊢[l'] f : (Expr.pi A R).subst σ)
    (hR : E ∣ (A, k) :: Δ ⊢[l] R)
    (hσ : WfSb E Γ σ Δ)
    (ha : E ∣ Γ ⊢[k] a : A.subst σ)
    (hBeq : R.subst (Expr.up σ) = B) :
    E ∣ Γ ⊢[l] .app B f a : R.subst (Expr.snoc σ a) := by
  subst hmax
  subst hBeq
  have hB : E ∣ (A.subst σ, k) :: Γ ⊢[l] R.subst (Expr.up σ) :=
    hR.subst (hσ.up hR.wf_binder)
  have hf' : E ∣ Γ ⊢[max k l] f : .pi (A.subst σ) (R.subst (Expr.up σ)) := by
    simpa [Expr.subst] using hf
  exact subst_up_toSb R a σ ▸ WfTm.app hB hf' ha

private theorem app_spine_step_env {χ : Type*} {E : Axioms χ} {Γ Δ : Ctx χ}
    {vEnv : List (Val χ)} {σ : Nat → Expr χ} {A a : Expr χ} {va : Val χ} {k : Nat}
    (hEnv : EnvEqSb E Γ vEnv σ Δ)
    (hA : E ∣ Δ ⊢[k] A)
    (hva : ValEqTm E Γ k va a (A.subst σ)) :
    EnvEqSb E Γ (va :: vEnv) (Expr.snoc σ a) ((A, k) :: Δ) :=
  EnvEqSb.snoc hEnv hA hva

private theorem bvar_subst_eq {χ : Type*} (σ : Nat → Expr χ) (i : Nat) (e : Expr χ)
    (h : σ i = e) : Expr.subst σ (.bvar i) = e :=
  h

private theorem rename_bvar_eq {χ : Type*} (ξ : Nat → Nat) (i j : Nat) (h : ξ i = j) :
    Expr.rename (χ := χ) ξ (.bvar i) = .bvar j :=
  congrArg (Expr.bvar (χ := χ)) h

private theorem expr_congr₃ {α β γ δ : Type*} (f : α → β → γ → δ)
    {a a' : α} {b b' : β} {c c' : γ} (ha : a = a') (hb : b = b') (hc : c = c') :
    f a b c = f a' b' c' := by
  subst ha hb hc; rfl

private theorem expr_congr₅ {α β γ δ ε ζ : Type*} (f : α → β → γ → δ → ε → ζ)
    {a a' : α} {b b' : β} {c c' : γ} {d d' : δ} {e e' : ε}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') :
    f a b c d e = f a' b' c' d' e' := by
  subst ha hb hc hd he; rfl

private def iterUpQ (σ : Q(Nat → Expr Lean.Name)) : Nat → Q(Nat → Expr Lean.Name)
  | 0 => σ
  | k + 1 => q(Expr.up $(iterUpQ σ k))

private def evalRenNat (base : Nat) (depth : Nat) (i : Nat) : Nat :=
  if i < depth then i else i + base

/-- Prove `e.rename ξ = target` structurally without unfolding `CheckedDef.val` or `Nat.max`. -/
private partial def proveRenameEqM? (base : Nat) (depth : Nat)
    (ξ : Q(Nat → Nat)) (e target : Q(Expr Lean.Name)) :
    TypecheckerM (Option Q(($e).rename $ξ = $target)) := do
  match e with
  | ~q(.univ $l) =>
    match target with
    | ~q(.univ $l') =>
      if l == l' then
        have : $l =Q $l' := .unsafeIntro
        return some q(rfl)
      return none
    | _ => return none
  | ~q(.bvar $i) =>
    let some n := (← Lean.Meta.whnf i).rawNatLit? | return none
    match target with
    | ~q(.bvar $j) =>
      let some m := (← Lean.Meta.whnf j).rawNatLit? | return none
      if evalRenNat base depth n == m then
        let hnat : Q($ξ $i = $j) ← try
            pure (← Lean.Meta.mkEqRefl (Lean.mkApp ξ i) : Lean.Expr)
          catch _ =>
            return none
        return some q(rename_bvar_eq (χ := Lean.Name) $ξ $i $j $hnat)
      return none
    | _ => return none
  | ~q(.ax $c $A) =>
    match target with
    | ~q(.ax $c' $A') =>
      if c == c' then
        if let some hA ← proveRenameEqM? base depth ξ A A' then
          have : $c =Q $c' := .unsafeIntro
          return some q(congrArg (Expr.ax $c) $hA)
      return none
    | _ => return none
  | ~q(.pi $A $B) =>
    match target with
    | ~q(.pi $A' $B') =>
      if let some hA ← proveRenameEqM? base depth ξ A A' then
        if let some hB ← proveRenameEqM? base (depth + 1) q(Expr.upr $ξ) B B' then
          return some q(congrArg₂ Expr.pi $hA $hB)
      return none
    | _ => return none
  | ~q(.sigma $A $B) =>
    match target with
    | ~q(.sigma $A' $B') =>
      if let some hA ← proveRenameEqM? base depth ξ A A' then
        if let some hB ← proveRenameEqM? base (depth + 1) q(Expr.upr $ξ) B B' then
          return some q(congrArg₂ Expr.sigma $hA $hB)
      return none
    | _ => return none
  | ~q(.lam $A $b) =>
    match target with
    | ~q(.lam $A' $b') =>
      if let some hA ← proveRenameEqM? base depth ξ A A' then
        if let some hb ← proveRenameEqM? base (depth + 1) q(Expr.upr $ξ) b b' then
          return some q(congrArg₂ Expr.lam $hA $hb)
      return none
    | _ => return none
  | ~q(.app $B $f $a) =>
    match target with
    | ~q(.app $B' $f' $a') =>
      if let some hB ← proveRenameEqM? base (depth + 1) q(Expr.upr $ξ) B B' then
        if let some hf ← proveRenameEqM? base depth ξ f f' then
          if let some ha ← proveRenameEqM? base depth ξ a a' then
            return some q(expr_congr₃ Expr.app $hB $hf $ha)
      return none
    | _ => return none
  | ~q(.pair $B $f $s) =>
    match target with
    | ~q(.pair $B' $f' $s') =>
      if let some hB ← proveRenameEqM? base (depth + 1) q(Expr.upr $ξ) B B' then
        if let some hf ← proveRenameEqM? base depth ξ f f' then
          if let some hs ← proveRenameEqM? base depth ξ s s' then
            return some q(expr_congr₃ Expr.pair $hB $hf $hs)
      return none
    | _ => return none
  | ~q(.fst $A $B $p) =>
    match target with
    | ~q(.fst $A' $B' $p') =>
      if let some hA ← proveRenameEqM? base depth ξ A A' then
        if let some hB ← proveRenameEqM? base (depth + 1) q(Expr.upr $ξ) B B' then
          if let some hp ← proveRenameEqM? base depth ξ p p' then
            return some q(expr_congr₃ Expr.fst $hA $hB $hp)
      return none
    | _ => return none
  | ~q(.snd $A $B $p) =>
    match target with
    | ~q(.snd $A' $B' $p') =>
      if let some hA ← proveRenameEqM? base depth ξ A A' then
        if let some hB ← proveRenameEqM? base (depth + 1) q(Expr.upr $ξ) B B' then
          if let some hp ← proveRenameEqM? base depth ξ p p' then
            return some q(expr_congr₃ Expr.snd $hA $hB $hp)
      return none
    | _ => return none
  | ~q(.Id $A $a $b) =>
    match target with
    | ~q(.Id $A' $a' $b') =>
      if let some hA ← proveRenameEqM? base depth ξ A A' then
        if let some ha ← proveRenameEqM? base depth ξ a a' then
          if let some hb ← proveRenameEqM? base depth ξ b b' then
            return some q(expr_congr₃ Expr.Id $hA $ha $hb)
      return none
    | _ => return none
  | ~q(.refl $a) =>
    match target with
    | ~q(.refl $a') =>
      if let some ha ← proveRenameEqM? base depth ξ a a' then
        return some q(congrArg Expr.refl $ha)
      return none
    | _ => return none
  | ~q(.idRec $a $M $r $b $h) =>
    match target with
    | ~q(.idRec $a' $M' $r' $b' $h') =>
      if let some ha ← proveRenameEqM? base depth ξ a a' then
        if let some hM ← proveRenameEqM? base (depth + 2) q(Expr.upr (Expr.upr $ξ)) M M' then
          if let some hr ← proveRenameEqM? base depth ξ r r' then
            if let some hb ← proveRenameEqM? base depth ξ b b' then
              if let some hh ← proveRenameEqM? base depth ξ h h' then
                return some q(expr_congr₅ Expr.idRec $ha $hM $hr $hb $hh)
      return none
    | _ => return none
  | ~q(.el $a) =>
    match target with
    | ~q(.el $a') =>
      if let some ha ← proveRenameEqM? base depth ξ a a' then
        return some q(congrArg Expr.el $ha)
      return none
    | _ => return none
  | ~q(.code $A) =>
    match target with
    | ~q(.code $A') =>
      if let some hA ← proveRenameEqM? base depth ξ A A' then
        return some q(congrArg Expr.code $hA)
      return none
    | _ => return none
  | ~q(@CheckedDef.val _ $E' $d) =>
    let _ := E'
    if e == target then
      have : $target =Q $e := .unsafeIntro
      return some q(rename_of_isClosed $ξ ($d).wf_val.isClosed)
    return none
  | ~q(@CheckedAx.val _ $E' $ax) =>
    let _ := E'
    if e == target then
      have : $target =Q $e := .unsafeIntro
      return some q(rename_of_isClosed $ξ ($ax).wf_val.isClosed)
    return none
  | _ => return none

private def proveUpLt (σ : Q(Nat → Expr Lean.Name)) : (k i : Nat) → i < k → Lean.Expr
  | k + 1, 0, _ =>
    Lean.mkAppN (.const ``up_apply_zero [.zero]) #[q(Lean.Name), iterUpQ σ k]
  | k + 1, i + 1, h =>
    Lean.mkAppN (.const ``up_iter_lt_step [.zero])
      #[q(Lean.Name), iterUpQ σ k, Lean.mkNatLit i,
        proveUpLt σ k i (Nat.lt_of_succ_lt_succ h)]

private def proveUpGe (σ : Q(Nat → Expr Lean.Name)) (n : Nat) : (k : Nat) → Lean.Expr
  | 0 =>
    Lean.mkAppN (.const ``up_iter_ge_zero [.zero]) #[q(Lean.Name), σ, Lean.mkNatLit n]
  | k + 1 =>
    Lean.mkAppN (.const ``up_iter_ge_step [.zero])
      #[q(Lean.Name), iterUpQ σ k, σ, Lean.mkNatLit k, Lean.mkNatLit n, proveUpGe σ n k]

/-- Prove `e.subst (Expr.up^[shift] σ) = target` structurally without unfolding
`CheckedDef.val`, `CheckedAx.val`, or `Nat.max`. -/
private partial def proveSubstEqM? (σ σs : Q(Nat → Expr Lean.Name))
    (sb : List Q(Expr Lean.Name)) (shift : Nat) (e target : Q(Expr Lean.Name)) :
    TypecheckerM (Option Q(($e).subst $σs = $target)) := do
  match e with
  | ~q(.univ $l) =>
    match target with
    | ~q(.univ $l') =>
      if l == l' then
        have : $l =Q $l' := .unsafeIntro
        return some q(rfl)
      return none
    | _ => return none
  | ~q(.bvar $i) =>
    let some n := (← Lean.Meta.whnf i).rawNatLit? | return none
    if hlt : n < shift then
      match target with
      | ~q(.bvar $j) =>
        let some m := (← Lean.Meta.whnf j).rawNatLit? | return none
        if n == m then
          let hpf := proveUpLt σ shift n hlt
          let res := Lean.mkAppN (.const ``bvar_subst_eq [.zero])
            #[q(Lean.Name), σs, i, target, hpf]
          return some res
        return none
      | _ => return none
    else
      let off := n - shift
      if let some val := sb[off]? then
        let nameE : Lean.Expr := .const ``Lean.Name []
        let shE : Q(Nat) := Lean.mkNatLit shift
        let hsnoc : Lean.Expr ← try
            Lean.Meta.mkEqRefl val
          catch _ =>
            return none
        let hge0 := proveUpGe σ off shift
        let renFn : Q(Nat → Nat) :=
          .lam `x q(Nat) (Lean.mkAppN (.const ``Nat.add []) #[.bvar 0, shE]) .default
        let hge ← Lean.Meta.mkEqTrans hge0
          (← Lean.Meta.mkCongrArg
            (Lean.mkAppN (.const ``Expr.rename [.zero]) #[nameE, renFn])
            hsnoc)
        if shift == 0 then
          if val == target then
            let hz := Lean.mkAppN (.const ``rename_add_zero [.zero]) #[nameE, val]
            let htot ← Lean.Meta.mkEqTrans hge hz
            return some (Lean.mkAppN (.const ``bvar_subst_eq [.zero])
              #[nameE, σs, i, target, htot])
          return none
        else
          match ← proveRenameEqM? shift 0 renFn val target with
          | some hren =>
            let htot ← Lean.Meta.mkEqTrans hge hren
            return some (Lean.mkAppN (.const ``bvar_subst_eq [.zero])
              #[nameE, σs, i, target, htot])
          | none => return none
      return none
  | ~q(.ax $c $A) =>
    match target with
    | ~q(.ax $c' $A') =>
      if c == c' then
        if let some hA ← proveSubstEqM? σ σs sb shift A A' then
          have : $c =Q $c' := .unsafeIntro
          return some q(congrArg (Expr.ax $c) $hA)
      return none
    | _ => return none
  | ~q(.pi $A $B) =>
    match target with
    | ~q(.pi $A' $B') =>
      if let some hA ← proveSubstEqM? σ σs sb shift A A' then
        if let some hB ← proveSubstEqM? σ q(Expr.up $σs) sb (shift + 1) B B' then
          return some q(congrArg₂ Expr.pi $hA $hB)
      return none
    | _ => return none
  | ~q(.sigma $A $B) =>
    match target with
    | ~q(.sigma $A' $B') =>
      if let some hA ← proveSubstEqM? σ σs sb shift A A' then
        if let some hB ← proveSubstEqM? σ q(Expr.up $σs) sb (shift + 1) B B' then
          return some q(congrArg₂ Expr.sigma $hA $hB)
      return none
    | _ => return none
  | ~q(.lam $A $b) =>
    match target with
    | ~q(.lam $A' $b') =>
      if let some hA ← proveSubstEqM? σ σs sb shift A A' then
        if let some hb ← proveSubstEqM? σ q(Expr.up $σs) sb (shift + 1) b b' then
          return some q(congrArg₂ Expr.lam $hA $hb)
      return none
    | _ => return none
  | ~q(.app $B $f $a) =>
    match target with
    | ~q(.app $B' $f' $a') =>
      if let some hB ← proveSubstEqM? σ q(Expr.up $σs) sb (shift + 1) B B' then
        if let some hf ← proveSubstEqM? σ σs sb shift f f' then
          if let some ha ← proveSubstEqM? σ σs sb shift a a' then
            return some q(expr_congr₃ Expr.app $hB $hf $ha)
      return none
    | _ => return none
  | ~q(.pair $B $f $s) =>
    match target with
    | ~q(.pair $B' $f' $s') =>
      if let some hB ← proveSubstEqM? σ q(Expr.up $σs) sb (shift + 1) B B' then
        if let some hf ← proveSubstEqM? σ σs sb shift f f' then
          if let some hs ← proveSubstEqM? σ σs sb shift s s' then
            return some q(expr_congr₃ Expr.pair $hB $hf $hs)
      return none
    | _ => return none
  | ~q(.fst $A $B $p) =>
    match target with
    | ~q(.fst $A' $B' $p') =>
      if let some hA ← proveSubstEqM? σ σs sb shift A A' then
        if let some hB ← proveSubstEqM? σ q(Expr.up $σs) sb (shift + 1) B B' then
          if let some hp ← proveSubstEqM? σ σs sb shift p p' then
            return some q(expr_congr₃ Expr.fst $hA $hB $hp)
      return none
    | _ => return none
  | ~q(.snd $A $B $p) =>
    match target with
    | ~q(.snd $A' $B' $p') =>
      if let some hA ← proveSubstEqM? σ σs sb shift A A' then
        if let some hB ← proveSubstEqM? σ q(Expr.up $σs) sb (shift + 1) B B' then
          if let some hp ← proveSubstEqM? σ σs sb shift p p' then
            return some q(expr_congr₃ Expr.snd $hA $hB $hp)
      return none
    | _ => return none
  | ~q(.Id $A $a $b) =>
    match target with
    | ~q(.Id $A' $a' $b') =>
      if let some hA ← proveSubstEqM? σ σs sb shift A A' then
        if let some ha ← proveSubstEqM? σ σs sb shift a a' then
          if let some hb ← proveSubstEqM? σ σs sb shift b b' then
            return some q(expr_congr₃ Expr.Id $hA $ha $hb)
      return none
    | _ => return none
  | ~q(.refl $a) =>
    match target with
    | ~q(.refl $a') =>
      if let some ha ← proveSubstEqM? σ σs sb shift a a' then
        return some q(congrArg Expr.refl $ha)
      return none
    | _ => return none
  | ~q(.idRec $a $M $r $b $h) =>
    match target with
    | ~q(.idRec $a' $M' $r' $b' $h') =>
      if let some ha ← proveSubstEqM? σ σs sb shift a a' then
        if let some hM ← proveSubstEqM? σ q(Expr.up (Expr.up $σs)) sb (shift + 2) M M' then
          if let some hr ← proveSubstEqM? σ σs sb shift r r' then
            if let some hb ← proveSubstEqM? σ σs sb shift b b' then
              if let some hh ← proveSubstEqM? σ σs sb shift h h' then
                return some q(expr_congr₅ Expr.idRec $ha $hM $hr $hb $hh)
      return none
    | _ => return none
  | ~q(.el $a) =>
    match target with
    | ~q(.el $a') =>
      if let some ha ← proveSubstEqM? σ σs sb shift a a' then
        return some q(congrArg Expr.el $ha)
      return none
    | _ => return none
  | ~q(.code $A) =>
    match target with
    | ~q(.code $A') =>
      if let some hA ← proveSubstEqM? σ σs sb shift A A' then
        return some q(congrArg Expr.code $hA)
      return none
    | _ => return none
  | ~q(@CheckedDef.val _ $E' $d) =>
    let _ := E'
    if e == target then
      have : $target =Q $e := .unsafeIntro
      return some q(Expr.subst_of_isClosed $σs ($d).wf_val.isClosed)
    return none
  | ~q(@CheckedAx.val _ $E' $ax) =>
    let _ := E'
    if e == target then
      have : $target =Q $e := .unsafeIntro
      return some q(Expr.subst_of_isClosed $σs ($ax).wf_val.isClosed)
    return none
  | _ => return none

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
    let ⟨k, _⟩ ← evalSynthLvlFastM q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFastM q($k :: ($vΓ).toLvls) q($B)
    let leq ← equateNatM q($l) q(max $k $k')
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($k') q($B)
    return q(fun vΓ =>
      $leq ▸ WfTp.pi ($Bwf (vΓ.snoc ($vAeq vΓ ($Awf vΓ)))))
  | ~q(.sigma $A $B) => do
    let ⟨k, _⟩ ← evalSynthLvlFastM q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFastM q($k :: ($vΓ).toLvls) q($B)
    let leq ← equateNatM q($l) q(max $k $k')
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
    let ln ← equateNatM q($l) q($n + 1)
    let ⟨uMax, huMax⟩ ← getAxiomsUMaxEqM E
    let nmax ← ltNatM q($n) uMax
    return q(fun vΓ =>
      $ln ▸ WfTp.univ vΓ.wf_ctx (($huMax).symm ▸ $nmax))
  | ~q(.el $a) => do
    let ⟨uMax, huMax⟩ ← getAxiomsUMaxEqM E
    let lmax ← ltNatM q($l) uMax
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
    let le ← checkAxiomsLeM q($E') q($E)
    let ⟨dl, hdl⟩ ← projDefOrAxLvlM q(($defn).l) defn
    let hl ← equateNatM q($l) dl
    let nfTp : Q(Val Lean.Name) :=
      match ← reduceAxProj? q(($defn).nfTp) with
      | some v => v
      | none => q(($defn).nfTp)
    have : $nfTp =Q ($defn).nfTp := .unsafeIntro
    return ⟨nfTp, q(fun vΓ =>
      wk_closed_val vΓ.wf_ctx $le (($hl).trans ($hdl).symm) ($defn).wf_nfTp ($defn).wf_val)⟩
  | ~q(CheckedAx.val $ax) => do
    let le ← checkAxiomsLeM q(($ax).snocAxioms) q($E)
    let ⟨al, hal⟩ ← projDefOrAxLvlM q(($ax).l) ax
    let hl ← equateNatM q($l) al
    let nfTp : Q(Val Lean.Name) :=
      match ← reduceAxProj? q(($ax).nfTp) with
      | some v => v
      | none => q(($ax).nfTp)
    have : $nfTp =Q ($ax).nfTp := .unsafeIntro
    return ⟨nfTp, q(fun vΓ =>
      wk_closed_val vΓ.wf_ctx $le (($hl).trans ($hal).symm)
        (($ax).wf_nfTp.of_axioms_le ($ax).le_snocAxioms) ($ax).wf_val)⟩
  | ~q(.ax $c $A) => do
    let .inl ⟨A', l', get⟩ ← lookupAxiomM q($E) q($c)
      | throwError "could not find constant '{c}' in environment{Lean.indentExpr E}"
    let leq ← equateNatM q($l) q($l')
    let some hA ← proveExprEqM? q($A) q($A')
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
    let lm ← equateNatM q($l) q($m)
    return ⟨vA, q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, lk⟩ := $lk vΓ
      subst_vars
      exact ⟨_, vA, WfTm.bvar vΓ.wf_ctx lk⟩
    )⟩
  | ~q(.lam $A $b) => do
    let ⟨k, _⟩ ← evalSynthLvlFastM q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFastM q($k :: ($vΓ).toLvls) q($b)
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let ⟨vB, bB⟩ ← synthTm q(($vA, $k) :: $vΓ) q($k') q($b)
    let lmax ← equateNatM q($l) q(max $k $k')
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
    if let some res ← synthAppSpine? q($vΓ) q($l) q($t) then
      return res
    let ⟨k, _⟩ ← evalSynthLvlFastM q(($vΓ).toLvls) q($a)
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
    let ⟨k, _⟩ ← evalSynthLvlFastM q(($vΓ).toLvls) q($f)
    let ⟨k', _⟩ ← evalSynthLvlFastM q(($vΓ).toLvls) q($s)
    let lmax ← equateNatM q($l) q(max $k $k')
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
    let ⟨k', _⟩ ← evalSynthLvlFastM q($l :: ($vΓ).toLvls) q($B)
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
    let ⟨k, _⟩ ← evalSynthLvlFastM q(($vΓ).toLvls) q($A)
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
    let ⟨k, _⟩ ← evalSynthLvlFastM q(($vΓ).toLvls) q($a)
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
    let rec predNatEq (n : Q(Nat)) : TypecheckerM (Option ((k : Q(Nat)) × Q($n = $k + 1))) := do
      match n with
      | ~q(Nat.succ $k) => return some ⟨k, q(rfl)⟩
      | ~q($k + 1) => return some ⟨k, q(rfl)⟩
      | ~q(max $a $b) =>
        let some ⟨a', ha⟩ ← predNatEq a | return none
        let some ⟨b', hb⟩ ← predNatEq b | return none
        let ⟨r, hr⟩ ← simplifyNatM q(max $a' $b')
        have h : Q(max $a $b = $r + 1) :=
          q((congrArg₂ max $ha $hb).trans
            ((Nat.succ_max_succ $a' $b').trans (congrArg (· + 1) $hr)))
        return some ⟨r, h⟩
      | _ =>
        if let some (k + 1) := n.rawNatLit? then
          let kE : Q(Nat) := Lean.mkNatLit k
          let h ← Lean.Meta.mkEqRefl n
          return some ⟨kE, h⟩
        if !n.hasFVar then
          if let some (k + 1) ← (Lean.Meta.evalNat (← Lean.Meta.whnf n)).run then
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
    let ⟨uMax, huMax⟩ ← getAxiomsUMaxEqM E
    let lmax ← ltNatM q($k) uMax
    let Awf ← checkTp q($vΓ) q($k) q($A)
    return ⟨q(.univ $k), q(fun vΓ =>
      ($lk).symm ▸ ⟨_, ValEqTp.univ vΓ.wf_ctx (($huMax).symm ▸ $lmax),
        WfTm.code (($huMax).symm ▸ $lmax) ($Awf vΓ)⟩)⟩
  | t =>
    throwError "expected a term, got{Lean.indentExpr t}"

/-- Linear-time synthesis for an application spine headed by a `CheckedDef.val` or
`CheckedAx.val`. Reuses the head's closed `wf_tp` via `WfTp.inv_pi` and `WfTm.app` instead of
re-checking every intermediate `Π`-body annotation with `checkTp`. Returns `none` to fall back
to the general `.app` rule whenever a shape does not match. -/
partial def synthAppSpine? (vΓ : Q(TpEnv Lean.Name)) (l : Q(Nat)) (t : Q(Expr Lean.Name)) :
    TypecheckerM (Option ((vT : Q(Val Lean.Name)) × Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ →
      ∃ T, ValEqTp $E Γ $l $vT T ∧ ($E ∣ Γ ⊢[$l] ($t) : T)))) := do
  let rec peel (cur : Q(Expr Lean.Name)) (acc : List (Q(Expr Lean.Name) × Q(Expr Lean.Name))) :
      Q(Expr Lean.Name) × List (Q(Expr Lean.Name) × Q(Expr Lean.Name)) :=
    if cur.isAppOfArity ``Expr.app 4 then
      let args := cur.getAppArgs
      have B : Q(Expr Lean.Name) := args[1]!
      have f : Q(Expr Lean.Name) := args[2]!
      have a : Q(Expr Lean.Name) := args[3]!
      peel f ((B, a) :: acc)
    else
      (cur, acc)
  let (head, spine) := peel t []
  if spine.isEmpty then return none
  let rec go (curL : Q(Nat)) (tmpl : Q(Expr Lean.Name)) (curTm : Q(Expr Lean.Name))
      (Δ : Q(Ctx Lean.Name)) (vEnv : Q(List (Val Lean.Name))) (vLvls : Q(List Nat))
      (hLvls : Q($vLvls = List.map (·.snd) $Δ))
      (σ : Q(Nat → Expr Lean.Name)) (sb : List Q(Expr Lean.Name))
      (hTmpl : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → WfTp $E $Δ $curL $tmpl))
      (hEnv : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → EnvEqSb $E Γ $vEnv $σ $Δ))
      (hCur : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → WfTm $E Γ $curL (($tmpl).subst $σ) $curTm))
      (rest : List (Q(Expr Lean.Name) × Q(Expr Lean.Name))) :
      TypecheckerM (Option ((vT : Q(Val Lean.Name)) × Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ →
        ∃ T, ValEqTp $E Γ $l $vT T ∧ ($E ∣ Γ ⊢[$l] ($t) : T)))) := do
    match rest with
    | [] =>
      let hLeq ← equateNatM l curL
      let ⟨vOut, hvOut⟩ ← evalTp vEnv vLvls tmpl
      have : $curTm =Q $t := .unsafeIntro
      return some ⟨vOut, q(by as_aux_lemma =>
        introv vΓ
        have hEqL : $l = $curL := $hLeq
        subst hEqL
        exact ⟨($tmpl).subst $σ, $hvOut ($hEnv vΓ) $hLvls ($hTmpl vΓ), $hCur vΓ⟩)⟩
    | (B, a) :: rest' =>
      match tmpl with
      | ~q(.pi $A $R) =>
        let ⟨k, hA_lvl⟩ ← evalSynthLvlFastM vLvls A
        let ⟨l', hR_lvl⟩ ← evalSynthLvlFastM q($k :: $vLvls) R
        let hmax ← equateNatM curL q(max $k $l')
        let some hBeq ← proveSubstEqM? σ q(Expr.up $σ) sb 1 R B | return none
        let ⟨vA_arg, hA_arg⟩ ← synthTm vΓ k a
        let ⟨vA_tmpl, hEvalA⟩ ← evalTp vEnv vLvls A
        let hAeq ← equateTp q(($vΓ).length) k vA_arg vA_tmpl
        let ⟨va, hva⟩ ← evalTmId vΓ a
        let Δ' : Q(Ctx Lean.Name) := q(($A, $k) :: $Δ)
        let vLvls' : Q(List Nat) := q($k :: $vLvls)
        let hLvls' : Q($vLvls' = List.map (·.snd) $Δ') :=
          q(congrArg (List.cons $k) $hLvls)
        let σ' : Q(Nat → Expr Lean.Name) := q(Expr.snoc $σ $a)
        let curTm' : Q(Expr Lean.Name) := q(.app $B $curTm $a)
        let hR : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → WfTp $E $Δ' $l' $R) :=
          q(by as_aux_lemma =>
            introv vΓ
            have ⟨k', l'', _, hR⟩ := ($hTmpl vΓ).inv_pi
            have hk : k' = $k :=
              hR.wf_binder.lvl_eq_synthLvl.trans (by
                change synthLvl.go (List.map Prod.snd $Δ) $A = $k
                rw [← $hLvls]
                exact $hA_lvl)
            subst k'
            have hl'' : l'' = $l' :=
              hR.lvl_eq_synthLvl.trans (by
                change synthLvl.go ($k :: List.map Prod.snd $Δ) $R = $l'
                rw [← $hLvls]
                exact $hR_lvl)
            subst l''
            exact hR)
        let hCur' : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ →
            WfTm $E Γ $l' (($R).subst $σ') $curTm') :=
          q(by as_aux_lemma =>
            introv vΓ
            have hEnv := $hEnv vΓ
            have hR := $hR vΓ
            have hA_wf := hR.wf_binder
            have hvA_t := $hEvalA hEnv $hLvls hA_wf
            have ⟨_, hvA_a, ha⟩ := $hA_arg vΓ
            have hconv := $hAeq vΓ.length_eq hvA_a hvA_t
            have ha_t := ha.conv hconv
            exact app_spine_step $hmax ($hCur vΓ) hR hEnv.wf_sb ha_t $hBeq)
        let hEnv' : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ →
            EnvEqSb $E Γ ($va :: $vEnv) $σ' $Δ') :=
          q(by as_aux_lemma =>
            introv vΓ
            have hEnv := $hEnv vΓ
            have hR := $hR vΓ
            have hA_wf := hR.wf_binder
            have hvA_t := $hEvalA hEnv $hLvls hA_wf
            have ⟨_, hvA_a, ha⟩ := $hA_arg vΓ
            have hconv := $hAeq vΓ.length_eq hvA_a hvA_t
            have ha_t := ha.conv hconv
            have hva := ($hva vΓ ha_t)
            exact app_spine_step_env hEnv hA_wf hva)
        go l' R curTm' Δ' q($va :: $vEnv) vLvls' hLvls' σ' (a :: sb) hR hEnv' hCur' rest'
      | _ => return none
  let emptyCtx : Q(Ctx Lean.Name) := q([])
  let emptyLvls : Q(List Nat) := q([])
  let hLvls0 : Q($emptyLvls = List.map (·.snd) $emptyCtx) := q(rfl)
  match head with
  | ~q(@CheckedDef.val _ $E' $defn) => do
    let le ← checkAxiomsLeM q($E') q($E)
    let ⟨hl, hhl⟩ ← projDefOrAxLvlM q(($defn).l) defn
    let tp : Q(Expr Lean.Name) := match ← reduceAxProj? q(($defn).tp) with
      | some v => v
      | none => q(($defn).tp)
    have : $tp =Q ($defn).tp := .unsafeIntro
    let hTmpl : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → WfTp $E $emptyCtx $hl $tp) :=
      q(fun _ => ($hhl).symm ▸ ($defn).wf_tp.of_axioms_le $le)
    let hCur : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → WfTm $E Γ $hl (($tp).subst Expr.bvar) $head) :=
      q(fun vΓ => by
        rw [Expr.subst_bvar]
        exact ($hhl).symm ▸ wk_closed_tm_tp vΓ.wf_ctx $le ($defn).wf_val)
    let hEnv : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → EnvEqSb $E Γ [] Expr.bvar $emptyCtx) :=
      q(fun vΓ => EnvEqSb.nil Expr.bvar vΓ.wf_ctx)
    go hl tp head emptyCtx q([]) emptyLvls hLvls0 q(Expr.bvar) [] hTmpl hEnv hCur spine
  | ~q(@CheckedAx.val _ $E' $ax) => do
    let le ← checkAxiomsLeM q(($ax).snocAxioms) q($E)
    let ⟨hl, hhl⟩ ← projDefOrAxLvlM q(($ax).l) ax
    let tp : Q(Expr Lean.Name) := match ← reduceAxProj? q(($ax).tp) with
      | some v => v
      | none => q(($ax).tp)
    have : $tp =Q ($ax).tp := .unsafeIntro
    let hTmpl : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → WfTp $E $emptyCtx $hl $tp) :=
      q(fun _ => ($hhl).symm ▸ ($ax).wf_tp.of_axioms_le
        ⟨Nat.le_trans ($ax).le_snocAxioms.1 ($le).1,
         fun _ _ h => ($le).2 (($ax).le_snocAxioms.2 h)⟩)
    let hCur : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → WfTm $E Γ $hl (($tp).subst Expr.bvar) $head) :=
      q(fun vΓ => by
        rw [Expr.subst_bvar]
        exact ($hhl).symm ▸ wk_closed_tm_tp vΓ.wf_ctx $le ($ax).wf_val)
    let hEnv : Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → EnvEqSb $E Γ [] Expr.bvar $emptyCtx) :=
      q(fun vΓ => EnvEqSb.nil Expr.bvar vΓ.wf_ctx)
    go hl tp head emptyCtx q([]) emptyLvls hLvls0 q(Expr.bvar) [] hTmpl hEnv hCur spine
  | _ => return none
end

end SynthLean
