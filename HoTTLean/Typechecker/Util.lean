import Qq

namespace Qq
open Lean Meta

def withLetDeclQ {n : Type → Type} {u : Level} {α : Type} [Monad n] [MonadControlT MetaM n]
    (name : Name) (type : Q(Sort u)) (val : Q($type)) (k : (v : Q($type)) → $v =Q $val → n α)
    (nondep : Bool := false) (kind : LocalDeclKind := .default) : n α :=
  withLetDecl name type val (fun x => k x .unsafeIntro) nondep kind

def mkLetFVarsQ {u : Level} {T : Q(Sort u)} (xs : Array Lean.Expr) (e : Q($T))
    (usedLetOnly := true) (generalizeNondepLet := true)
    (binderInfoForMVars := BinderInfo.implicit) : MetaM Q($T) :=
  mkLetFVars xs e (usedLetOnly := usedLetOnly) (generalizeNondepLet := generalizeNondepLet)
    (binderInfoForMVars := binderInfoForMVars)

end Qq

namespace SynthLean
open Qq

/-- Run a tactic on `mvarId` inside `MetaM`, returning any remaining goals. -/
def runTacticInMeta (mvarId : Lean.MVarId) (tac : Lean.Elab.Tactic.TacticM Unit) :
    Lean.MetaM (List Lean.MVarId) :=
  Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run mvarId tac

def tryRunTactic (mvarId : Lean.MVarId) (tac : Lean.Elab.Tactic.TacticM Unit) :
    Lean.MetaM (Option (List Lean.MVarId)) := do
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  try
    let goals ← runTacticInMeta mvarId tac
    return some goals
  catch _ =>
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    return none

def proveByOmega (prop : Q(Prop)) : Lean.MetaM Q($prop) := do
  let saved ← Lean.saveState
  let savedLog ← Lean.Core.getMessageLog
  let mvar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar prop
  let needsSimp := (prop.find? fun s =>
    s.isConstOf ``Nat.succ || s.isConstOf ``Nat.zero || s.rawNatLit? == some 0).isSome
  let goals? ← tryRunTactic mvar.mvarId! do
    if needsSimp then
      Lean.Elab.Tactic.evalTactic (← `(tactic| try simp only [Nat.add_zero, Nat.succ_eq_add_one]))
    Lean.Elab.Tactic.evalTactic (← `(tactic| omega))
  match goals? with
  | some [] =>
    let pf ← Lean.instantiateMVars mvar
    if !pf.hasSorry && !pf.hasMVar then
      return pf
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    throwError "failed to prove{Lean.indentExpr prop}"
  | _ =>
    Lean.restoreState saved
    Lean.Core.setMessageLog savedLog
    throwError "failed to prove{Lean.indentExpr prop}"

theorem max_add_right_eq (a b k : Nat) : max a b + k = max (a + k) (b + k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Nat.add_succ, ih, Nat.succ_max_succ]

theorem max_add_le_mpr {a b k c : Nat} (h₁ : a + k ≤ c) (h₂ : b + k ≤ c) :
    max a b + k ≤ c :=
  (max_add_right_eq a b k).symm ▸ Nat.max_le.mpr ⟨h₁, h₂⟩

theorem le_max_add_left {a b₁ b₂ k : Nat} (h : a ≤ b₁ + k) :
    a ≤ max b₁ b₂ + k :=
  Nat.le_trans h (Nat.add_le_add_right (Nat.le_max_left b₁ b₂) k)

theorem le_max_add_right {a b₁ b₂ k : Nat} (h : a ≤ b₂ + k) :
    a ≤ max b₁ b₂ + k :=
  Nat.le_trans h (Nat.add_le_add_right (Nat.le_max_right b₁ b₂) k)

/-- Return `true` if `e` contains `Max.max` or `Nat.max` anywhere as a constant. -/
def hasMaxNode (e : Lean.Expr) : Bool :=
  (e.find? fun s => s.isConstOf ``Max.max || s.isConstOf ``Nat.max).isSome

/-- Count `max` nodes in a `Nat` expression to guard against expensive `omega` calls. -/
partial def countMaxNodes : Lean.Expr → Nat
  | e =>
    if e.isAppOfArity ``Max.max 4 then
      let args := e.getAppArgs
      1 + countMaxNodes args[2]! + countMaxNodes args[3]!
    else if e.isAppOfArity ``Nat.max 2 then
      let args := e.getAppArgs
      1 + countMaxNodes args[0]! + countMaxNodes args[1]!
    else
      match e with
      | .app f a => countMaxNodes f + countMaxNodes a
      | .lam _ t b _ => countMaxNodes t + countMaxNodes b
      | .forallE _ t b _ => countMaxNodes t + countMaxNodes b
      | .letE _ t v b _ => countMaxNodes t + countMaxNodes v + countMaxNodes b
      | .mdata _ b => countMaxNodes b
      | _ => 0

/-- Check whether `e` is built solely from `Nat` literals, free variables, `max`, `Nat.succ`,
and trailing `+ k` for closed terms `k`. On this fragment `proveLeMax?` is complete. -/
partial def isMaxAddFrag (e : Lean.Expr) : Bool :=
  if e.isFVar || e.rawNatLit?.isSome || e.isConstOf ``Nat.zero then true
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    e.getAppArgs[1]!.rawNatLit?.isSome
  else if e.isAppOfArity ``Nat.succ 1 then
    isMaxAddFrag e.getAppArgs[0]!
  else if e.isAppOfArity ``Max.max 4 then
    let args := e.getAppArgs
    isMaxAddFrag args[2]! && isMaxAddFrag args[3]!
  else if e.isAppOfArity ``Nat.max 2 then
    let args := e.getAppArgs
    isMaxAddFrag args[0]! && isMaxAddFrag args[1]!
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    let args := e.getAppArgs
    isMaxAddFrag args[4]! && !args[5]!.hasFVar
  else if e.isAppOfArity ``Nat.add 2 then
    let args := e.getAppArgs
    isMaxAddFrag args[0]! && !args[1]!.hasFVar
  else
    false

private def natExpr : Lean.Expr := q(Nat)
private def natMaxInst : Lean.Expr := (q(max (0 : Nat) 0) : Lean.Expr).getAppArgs[1]!
private def natHAddInst : Lean.Expr := (q((0 : Nat) + 0) : Lean.Expr).getAppArgs[3]!
private def natHSubInst : Lean.Expr := (q((0 : Nat) - 0) : Lean.Expr).getAppArgs[3]!

/-- Fast exact matcher for `max a b : Nat` without invoking `Meta.isDefEq`. -/
private def matchMaxPure? (e : Lean.Expr) : Option (Q(Nat) × Q(Nat)) :=
  if e.isAppOfArity ``Max.max 4 then
    let args := e.getAppArgs
    if args[0]! == natExpr && args[1]! == natMaxInst then
      some (args[2]!, args[3]!)
    else none
  else if e.isAppOfArity ``Nat.max 2 then
    let args := e.getAppArgs
    some (args[0]!, args[1]!)
  else none

/-- Fast exact matcher for `a + b : Nat` without invoking `Meta.isDefEq`. -/
private def matchAddPure? (e : Lean.Expr) : Option (Q(Nat) × Q(Nat)) :=
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let args := e.getAppArgs
    if args[0]! == natExpr && args[1]! == natExpr &&
        args[2]! == natExpr && args[3]! == natHAddInst then
      some (args[4]!, args[5]!)
    else none
  else if e.isAppOfArity ``Nat.add 2 then
    let args := e.getAppArgs
    some (args[0]!, args[1]!)
  else none

/-- Fast exact matcher for `a - b : Nat` without invoking `Meta.isDefEq`. -/
private def matchSubPure? (e : Lean.Expr) : Option (Q(Nat) × Q(Nat)) :=
  if e.isAppOfArity ``HSub.hSub 6 then
    let args := e.getAppArgs
    if args[0]! == natExpr && args[1]! == natExpr &&
        args[2]! == natExpr && args[3]! == natHSubInst then
      some (args[4]!, args[5]!)
    else none
  else if e.isAppOfArity ``Nat.sub 2 then
    let args := e.getAppArgs
    some (args[0]!, args[1]!)
  else none

/-- Fast exact matcher for `Nat.succ a` without invoking `Meta.isDefEq`. -/
private def matchSuccPure? (e : Lean.Expr) : Option Q(Nat) :=
  if e.isAppOfArity ``Nat.succ 1 then
    some e.getAppArgs[0]!
  else none

/-- Fast exact check for `0 : Nat` without invoking `Meta.isDefEq`. -/
private def isZeroPure (e : Lean.Expr) : Bool :=
  e.isConstOf ``Nat.zero ||
  e.rawNatLit? == some 0 ||
  (e.isAppOfArity ``OfNat.ofNat 3 &&
    e.getAppArgs[0]! == natExpr &&
    e.getAppArgs[1]!.rawNatLit? == some 0)

private structure IteMaxZeroView where
  alpha : Lean.Expr
  cond : Lean.Expr
  inst : Lean.Expr
  tBr : Lean.Expr
  eBr : Lean.Expr
  a : Q(Nat)
  b : Q(Nat)

/-- Fast exact matcher for `if b = 0 then 0 else max a b : Nat` without invoking `Meta.isDefEq`. -/
private def matchIteMaxZero? (e : Lean.Expr) : Option IteMaxZeroView :=
  if !e.isAppOfArity ``ite 5 then none
  else
    let args := e.getAppArgs
    let alpha := args[0]!
    let cond := args[1]!
    let inst := args[2]!
    let tBr := args[3]!
    let eBr := args[4]!
    if alpha != natExpr || !isZeroPure tBr || !cond.isAppOfArity ``Eq 3 then none
    else
      let eqArgs := cond.getAppArgs
      if eqArgs[0]! != natExpr || !isZeroPure eqArgs[2]! then none
      else
        let b : Q(Nat) := eqArgs[1]!
        match matchMaxPure? eBr with
        | some (a, b2) =>
          if b2 == b then
            some { alpha, cond, inst, tBr, eBr, a, b }
          else none
        | none => none

private def mkIteEqLeft (v : IteMaxZeroView) (hc : Lean.Expr) : Lean.Expr :=
  Lean.mkAppN (.const ``ite_eq_left [Lean.Level.one])
    #[v.cond, v.inst, hc, v.alpha, v.tBr, v.eBr]

private def mkIteEqRight (v : IteMaxZeroView) (hnc : Lean.Expr) : Lean.Expr :=
  Lean.mkAppN (.const ``ite_eq_right [Lean.Level.one])
    #[v.cond, v.inst, hnc, v.alpha, v.tBr, v.eBr]

/-- Fast check for a syntactic `Nat` literal (`rawNatLit`, `Nat.zero`, or `OfNat.ofNat Nat`). -/
private def isPlainNatLit? (e : Lean.Expr) : Option Nat :=
  if let some v := e.rawNatLit? then some v
  else if e.isConstOf ``Nat.zero then some 0
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    let args := e.getAppArgs
    if args[0]! == natExpr &&
        args[2]!.isAppOfArity ``instOfNatNat 1 &&
        args[2]!.appArg! == args[1]! then
      args[1]!.rawNatLit?
    else none
  else none

/-- Extract the constant value of a closed `Nat` expression without unfolding fvars. -/
private def closedNatLit? (e : Lean.Expr) : Lean.MetaM (Option Nat) := do
  if e.isFVar then return none
  if let some v := isPlainNatLit? e then return some v
  if !e.hasFVar then
    return ← Lean.Meta.evalNat e
  return none

/-- Evaluate a closed `Nat` expression, skipping `whnf` when already a syntactic literal. -/
private def evalClosedNat? (e : Lean.Expr) : Lean.MetaM (Option Nat) := do
  if let some v := isPlainNatLit? e then return some v
  Lean.Meta.evalNat (← Lean.Meta.whnf e)

theorem peel_add_eq {a b k n s : Nat} (hb : a = b + k) (hs : k + n = s) :
    a + n = b + s :=
  (congrArg (· + n) hb).trans ((Nat.add_assoc b k n).trans (congrArg (b + ·) hs))

theorem peel_succ_eq {a b k s : Nat} (hb : a = b + k) (hs : k + 1 = s) :
    Nat.succ a = b + s :=
  (congrArg Nat.succ hb).trans ((Nat.add_assoc b k 1).trans (congrArg (b + ·) hs))

theorem add_le_add_of_eq {a b ba ka kb : Nat}
    (ha : a = ba + ka) (hb : b = ba + kb) (hk : ka ≤ kb) : a ≤ b := by
  subst ha hb; exact Nat.add_le_add_left hk ba

theorem le_add_of_eq {a b bb kb : Nat}
    (hb : b = bb + kb) (hk : a ≤ kb) : a ≤ b := by
  subst hb; exact Nat.le_trans hk (Nat.le_add_left kb bb)

private structure AddConstView (e : Q(Nat)) where
  base : Q(Nat)
  offset : Nat
  offsetE : Q(Nat)
  eq : Q($e = $base + $offsetE)

private def mkNatLitQ (n : Nat) : Q(Nat) :=
  Lean.mkRawNatLit n

/-- Peel trailing `+ k` / `Nat.succ` offsets from a `Nat` expression,
returning `(base, offset, offsetE, eq : e = base + offsetE)`. -/
private partial def peelAddConst (e : Q(Nat)) : Lean.MetaM (AddConstView e) := do
  if e.isFVar || e.rawNatLit?.isSome || e.isConstOf ``Nat.zero then
    return { base := e, offset := 0, offsetE := q(0), eq := q((Nat.add_zero $e).symm) }
  if let some (a, n) := matchAddPure? e then
    have : $e =Q $a + $n := .unsafeIntro
    match ← closedNatLit? n with
    | some vn =>
      let v ← peelAddConst a
      let s := v.offset + vn
      let sE : Q(Nat) := mkNatLitQ s
      let kE : Q(Nat) := v.offsetE
      let litOk := isPlainNatLit? n == some vn
      if litOk || (← Lean.Meta.isDefEq q($kE + $n) sE) then
        let hs ← Lean.Meta.mkEqRefl q($kE + $n)
        let pf := Lean.mkAppN (.const ``peel_add_eq [])
          #[a, v.base, kE, n, sE, v.eq, hs]
        return { base := v.base, offset := s, offsetE := sE, eq := pf }
      else
        return { base := e, offset := 0, offsetE := q(0), eq := q((Nat.add_zero $e).symm) }
    | none =>
      return { base := e, offset := 0, offsetE := q(0), eq := q((Nat.add_zero $e).symm) }
  if let some a := matchSuccPure? e then
    have : $e =Q Nat.succ $a := .unsafeIntro
    let v ← peelAddConst a
    let s := v.offset + 1
    let sE : Q(Nat) := mkNatLitQ s
    let kE : Q(Nat) := v.offsetE
    let hs ← Lean.Meta.mkEqRefl q($kE + 1)
    let pf := Lean.mkAppN (.const ``peel_succ_eq [])
      #[a, v.base, kE, sE, v.eq, hs]
    return { base := v.base, offset := s, offsetE := sE, eq := pf }
  return { base := e, offset := 0, offsetE := q(0), eq := q((Nat.add_zero $e).symm) }

/-- View the outer `max` constructor of a `Nat` expression if present. -/
private def matchMax? (e : Q(Nat)) : Lean.MetaM (Option (Q(Nat) × Q(Nat))) := do
  return matchMaxPure? e

/-- Prove `a ≤ b` structurally by splitting `max` and peeling trailing `+ k` / `Nat.succ`
offsets, avoiding `omega`'s exponential case splitting. -/
partial def proveLeMax? (a b : Q(Nat)) : Lean.MetaM (Option Q($a ≤ $b)) := do
  if a == b then
    have : $a =Q $b := .unsafeIntro
    return some q(Nat.le_refl $a)
  -- Closed literals.
  if let (some va, some vb) := (← closedNatLit? a, ← closedNatLit? b) then
    if va ≤ vb then
      let pf ← Lean.Meta.mkEqRefl q(decide ($a ≤ $b))
      return some (← Lean.Meta.mkAppM ``of_decide_eq_true #[pf])
    return none
  if let some 0 ← closedNatLit? a then
    have : $a =Q 0 := .unsafeIntro
    return some q(Nat.zero_le $b)
  -- `max a₁ a₂ ≤ b` iff `a₁ ≤ b ∧ a₂ ≤ b`.
  if let some (a₁, a₂) ← matchMax? a then
    have : $a =Q max $a₁ $a₂ := .unsafeIntro
    let some h₁ ← proveLeMax? a₁ b | return none
    let some h₂ ← proveLeMax? a₂ b | return none
    return some q(Nat.max_le.mpr ⟨$h₁, $h₂⟩)
  -- `(max a₁ a₂) + ka ≤ b` iff `a₁ + ka ≤ b ∧ a₂ + ka ≤ b`.
  let va ← peelAddConst a
  let ba : Q(Nat) := va.base
  let kEa : Q(Nat) := va.offsetE
  let ha : Q($a = $ba + $kEa) := va.eq
  if va.offset > 0 then
    if let some (a₁, a₂) ← matchMax? ba then
      have : $ba =Q max $a₁ $a₂ := .unsafeIntro
      let some h₁ ← proveLeMax? q($a₁ + $kEa) b | return none
      let some h₂ ← proveLeMax? q($a₂ + $kEa) b | return none
      have hmid : Q(max $a₁ $a₂ + $kEa ≤ $b) := q(max_add_le_mpr $h₁ $h₂)
      return some q(($ha).symm ▸ $hmid)
  -- `a ≤ max b₁ b₂`: try `a ≤ b₁` or `a ≤ b₂`.
  if let some (b₁, b₂) ← matchMax? b then
    have : $b =Q max $b₁ $b₂ := .unsafeIntro
    if let some h₁ ← proveLeMax? a b₁ then
      return some q(Nat.le_trans $h₁ (Nat.le_max_left $b₁ $b₂))
    if let some h₂ ← proveLeMax? a b₂ then
      return some q(Nat.le_trans $h₂ (Nat.le_max_right $b₁ $b₂))
    return none
  -- `a ≤ (max b₁ b₂) + kb`: try `a ≤ b₁ + kb` or `a ≤ b₂ + kb`.
  let vb ← peelAddConst b
  let bb : Q(Nat) := vb.base
  let kEb : Q(Nat) := vb.offsetE
  let hb : Q($b = $bb + $kEb) := vb.eq
  if vb.offset > 0 then
    if let some (b₁, b₂) ← matchMax? bb then
      have : $bb =Q max $b₁ $b₂ := .unsafeIntro
      if let some h₁ ← proveLeMax? a q($b₁ + $kEb) then
        have hmid : Q($a ≤ max $b₁ $b₂ + $kEb) := q(le_max_add_left $h₁)
        return some q(($hb).symm ▸ $hmid)
      if let some h₂ ← proveLeMax? a q($b₂ + $kEb) then
        have hmid : Q($a ≤ max $b₁ $b₂ + $kEb) := q(le_max_add_right $h₂)
        return some q(($hb).symm ▸ $hmid)
      return none
  -- Same base: `ba + ka ≤ bb + kb` when `ba == bb ∧ ka ≤ kb`.
  if ba == bb && va.offset ≤ vb.offset then
    let hkPf ← Lean.Meta.mkEqRefl q(decide ($kEa ≤ $kEb))
    let hk ← Lean.Meta.mkAppM ``of_decide_eq_true #[hkPf]
    let pf := Lean.mkAppN (.const ``add_le_add_of_eq [])
      #[a, b, ba, kEa, kEb, ha, hb, hk]
    return some pf
  -- Literal `c ≤ bb + kb` when `c ≤ kb`.
  if let some c ← closedNatLit? a then
    if c ≤ vb.offset then
      let hkPf ← Lean.Meta.mkEqRefl q(decide ($a ≤ $kEb))
      let hk ← Lean.Meta.mkAppM ``of_decide_eq_true #[hkPf]
      let pf := Lean.mkAppN (.const ``le_add_of_eq [])
        #[a, b, bb, kEb, hb, hk]
      return some pf
  return none

/-- Collect flattened `max` atoms from `e`, dropping `0` literals. -/
private partial def collectMaxAtoms (e : Q(Nat)) (acc : Array Q(Nat)) :
    Lean.MetaM (Array Q(Nat)) := do
  if let some 0 ← closedNatLit? e then
    return acc
  if let some (a, b) := matchMaxPure? e then
    let acc ← collectMaxAtoms a acc
    collectMaxAtoms b acc
  else
    return acc.push e

/-- Build a left-associated `max` tree from a non-empty array of atoms (or `0` if empty). -/
private def mkMaxTree (atoms : Array Q(Nat)) : Q(Nat) :=
  match atoms.toList with
  | [] => q(0)
  | x :: xs => xs.foldl (fun acc y => q(max $acc $y)) x

/-- Deduplicate and drop structurally dominated atoms from a `max` expression. -/
private def dedupMaxAtoms (atoms : Array Q(Nat)) : Lean.MetaM (Array Q(Nat)) := do
  let mut kept : Array Q(Nat) := #[]
  for a in atoms do
    if let some 0 ← closedNatLit? a then continue
    -- Skip `a` if already dominated by some kept atom.
    let mut dominated := false
    for k in kept do
      if (← proveLeMax? a k).isSome then
        dominated := true
        break
    if dominated then continue
    -- Drop any previously kept atoms dominated by `a`.
    let mut kept' : Array Q(Nat) := #[]
    for k in kept do
      if (← proveLeMax? k a).isNone then
        kept' := kept'.push k
    kept := kept'.push a
  return kept

/-- Try to prove `n = m` without invoking `omega` or unfolding `Nat.max`. -/
def proveNatEq? (n m : Q(Nat)) : Lean.MetaM (Option Q($n = $m)) := do
  if n == m then
    return some (← Lean.Meta.mkEqRefl n)
  if ← Lean.Meta.withReducible (Lean.Meta.isDefEq n m) then
    return some (← Lean.Meta.mkEqRefl n)
  if !n.hasFVar && !m.hasFVar then
    if let (some vn, some vm) := (← evalClosedNat? n, ← evalClosedNat? m) then
      if vn == vm then
        return some (← Lean.Meta.mkEqRefl n)
      return none
  if let some h₁ ← proveLeMax? n m then
    if let some h₂ ← proveLeMax? m n then
      return some q(Nat.le_antisymm $h₁ $h₂)
  if !(hasMaxNode n || hasMaxNode m) then
    if ← Lean.Meta.isDefEq n m then
      return some (← Lean.Meta.mkEqRefl n)
  return none

/-- Try to prove `n ≠ m` without invoking `omega` or unfolding `Nat.max`. -/
def proveNatNe? (n m : Q(Nat)) : Lean.MetaM (Option Q($n ≠ $m)) := do
  if n == m then return none
  if !n.hasFVar && !m.hasFVar then
    if let (some vn, some vm) := (← evalClosedNat? n, ← evalClosedNat? m) then
      if vn != vm then
        let pf ← Lean.Meta.mkEqRefl q(decide ($n ≠ $m))
        return some (← Lean.Meta.mkAppM ``of_decide_eq_true #[pf])
      return none
  if let some h ← proveLeMax? q($n + 1) m then
    return some q(Nat.ne_of_lt $h)
  if let some h ← proveLeMax? q($m + 1) n then
    return some q((Nat.ne_of_lt $h).symm)
  return none

def equateNat (n m : Q(Nat)) : Lean.MetaM Q($n = $m) := do
  if let some pf ← proveNatEq? n m then
    return pf
  if !n.hasFVar && !m.hasFVar then
    if let (some vn, some vm) := (← evalClosedNat? n, ← evalClosedNat? m) then
      if vm != vn then throwError "equality does not hold{Lean.indentD ""}{n} = {m}"
      return ← Lean.Meta.mkEqRefl n
  proveByOmega q($n = $m)

def ltNat (n m : Q(Nat)) : Lean.MetaM Q($n < $m) := do
  if !n.hasFVar && !m.hasFVar then
    if let (some vn, some vm) := (← evalClosedNat? n, ← evalClosedNat? m) then
      if vm <= vn then throwError "inequality does not hold{Lean.indentD ""}{n} < {m}"
      let pf ← Lean.Meta.mkEqRefl q(decide ($n < $m))
      return ← Lean.Meta.mkAppM ``of_decide_eq_true #[pf]
  if let some h ← proveLeMax? q($n + 1) m then
    return h
  proveByOmega q($n < $m)

def leNat (n m : Q(Nat)) : Lean.MetaM Q($n ≤ $m) := do
  if n == m then
    have : $n =Q $m := .unsafeIntro
    return q(Nat.le_refl $n)
  if ← Lean.Meta.withReducible (Lean.Meta.isDefEq n m) then
    let pf ← Lean.Meta.mkAppM ``Nat.le_refl #[n]
    return pf
  if !n.hasFVar && !m.hasFVar then
    if let (some vn, some vm) := (← evalClosedNat? n, ← evalClosedNat? m) then
      if vm < vn then throwError "inequality does not hold{Lean.indentD ""}{n} ≤ {m}"
      let pf ← Lean.Meta.mkEqRefl q(decide ($n ≤ $m))
      return ← Lean.Meta.mkAppM ``of_decide_eq_true #[pf]
  if let some h ← proveLeMax? n m then
    return h
  if !(hasMaxNode n || hasMaxNode m) then
    if ← Lean.Meta.isDefEq n m then
      let pf ← Lean.Meta.mkAppM ``Nat.le_refl #[n]
      return pf
  proveByOmega q($n ≤ $m)

/-- Simplify a `Nat` expression while preserving symbolic `max` / `+ 1` structure
for readability and `omega`. Closed subexpressions are evaluated to literals, and
`max` trees are flattened and deduplicated structurally. -/
partial def simplifyNat (e : Q(Nat)) : Lean.MetaM ((r : Q(Nat)) × Q($e = $r)) := do
  if e.isFVar then
    return ⟨e, q(rfl)⟩
  if !e.hasFVar then
    if let some v := isPlainNatLit? e then
      let r : Q(Nat) := Lean.mkNatLit v
      return ⟨r, ← Lean.Meta.mkEqRefl e⟩
    if let some v ← Lean.Meta.evalNat (← Lean.Meta.whnf e) then
      let r : Q(Nat) := Lean.mkNatLit v
      let hr ← Lean.Meta.mkEqRefl e
      return ⟨r, hr⟩
  if let some (a, b) := matchMaxPure? e then
    have : $e =Q max $a $b := .unsafeIntro
    let ⟨a', ha⟩ ← simplifyNat a
    let ⟨b', hb⟩ ← simplifyNat b
    let hmax : Q(max $a $b = max $a' $b') :=
      if a' == a && b' == b then
        have : $a' =Q $a := .unsafeIntro
        have : $b' =Q $b := .unsafeIntro
        q(rfl)
      else q(congr (congrArg max $ha) $hb)
    if a' == b' then
      have : $b' =Q $a' := .unsafeIntro
      return ⟨a', q(($hmax).trans (Nat.max_self $a'))⟩
    if let some 0 ← closedNatLit? a' then
      have : $a' =Q 0 := .unsafeIntro
      return ⟨b', q(($hmax).trans (Nat.zero_max $b'))⟩
    if let some 0 ← closedNatLit? b' then
      have : $b' =Q 0 := .unsafeIntro
      return ⟨a', q(($hmax).trans (Nat.max_zero $a'))⟩
    if !a'.hasFVar && !b'.hasFVar then
      if let some v ← Lean.Meta.evalNat (← Lean.Meta.whnf q(max $a' $b')) then
        let r : Q(Nat) := Lean.mkNatLit v
        let hr ← equateNat q(max $a' $b') r
        let h ← Lean.Meta.mkAppM ``Eq.trans #[hmax, hr]
        return ⟨r, h⟩
    if let some hle ← proveLeMax? a' b' then
      return ⟨b', q(($hmax).trans (Nat.max_eq_right $hle))⟩
    if let some hle ← proveLeMax? b' a' then
      return ⟨a', q(($hmax).trans (Nat.max_eq_left $hle))⟩
    -- Flatten and deduplicate nested `max` trees structurally.
    let atoms ← collectMaxAtoms q(max $a' $b') #[]
    if atoms.size > 2 then
      let kept ← dedupMaxAtoms atoms
      if kept.size < atoms.size then
        let r : Q(Nat) := mkMaxTree kept
        if let some h₁ ← proveLeMax? q(max $a' $b') r then
          if let some h₂ ← proveLeMax? r q(max $a' $b') then
            return ⟨r, q(($hmax).trans (Nat.le_antisymm $h₁ $h₂))⟩
    -- Only fall back to `omega` outside the complete `proveLeMax?` fragment for small `max` trees.
    if !(isMaxAddFrag a' && isMaxAddFrag b') && countMaxNodes a' + countMaxNodes b' ≤ 3 then
      try
        let hle ← proveByOmega q($a' ≤ $b')
        return ⟨b', q(($hmax).trans (Nat.max_eq_right $hle))⟩
      catch _ => pure ()
      try
        let hle ← proveByOmega q($b' ≤ $a')
        return ⟨a', q(($hmax).trans (Nat.max_eq_left $hle))⟩
      catch _ => pure ()
    return ⟨q(max $a' $b'), hmax⟩
  if let some (a, n) := matchAddPure? e then
    if (← closedNatLit? n) == some 1 then
      have : $e =Q $a + 1 := .unsafeIntro
      let ⟨a', ha⟩ ← simplifyNat a
      let h1 : Q($a + 1 = $a' + 1) :=
        if a' == a then
          have : $a' =Q $a := .unsafeIntro
          q(rfl)
        else q(congrArg (fun n : Nat => n + 1) $ha)
      if !a'.hasFVar then
        if let some v ← Lean.Meta.evalNat (← Lean.Meta.whnf a') then
          let r : Q(Nat) := Lean.mkNatLit (v + 1)
          let hr ← equateNat q($a' + 1) r
          let h ← Lean.Meta.mkEqTrans h1 hr
          return ⟨r, h⟩
      return ⟨q($a' + 1), h1⟩
  if let some (a, n) := matchSubPure? e then
    if (← closedNatLit? n) == some 1 then
      have : $e =Q $a - 1 := .unsafeIntro
      let ⟨a', ha⟩ ← simplifyNat a
      let h1 : Q($a - 1 = $a' - 1) :=
        if a' == a then
          have : $a' =Q $a := .unsafeIntro
          q(rfl)
        else q(congrArg (fun n : Nat => n - 1) $ha)
      if let some (x, m) := matchAddPure? a' then
        if (← closedNatLit? m) == some 1 then
          have : $a' =Q $x + 1 := .unsafeIntro
          let h2 ← Lean.Meta.mkAppM ``Nat.add_sub_cancel #[x, q(1)]
          let h ← Lean.Meta.mkEqTrans h1 h2
          return ⟨x, h⟩
      if let some x := matchSuccPure? a' then
        have : $a' =Q Nat.succ $x := .unsafeIntro
        let h2 ← Lean.Meta.mkAppM ``Nat.succ_sub_one #[x]
        let h ← Lean.Meta.mkEqTrans h1 h2
        return ⟨x, h⟩
      if !a'.hasFVar then
        if let some v ← Lean.Meta.evalNat (← Lean.Meta.whnf a') then
          let r : Q(Nat) := Lean.mkNatLit (v - 1)
          let hr ← equateNat q($a' - 1) r
          let h ← Lean.Meta.mkEqTrans h1 hr
          return ⟨r, h⟩
      return ⟨q($a' - 1), h1⟩
  if let some v := matchIteMaxZero? e then
    let a := v.a
    let b := v.b
    let ⟨b', hb⟩ ← simplifyNat b
    let ⟨a', ha⟩ ← simplifyNat a
    if !b'.hasFVar then
      if let some vb ← Lean.Meta.evalNat (← Lean.Meta.whnf b') then
        if vb == 0 then
          let pf ← Lean.Meta.mkEqRefl q(decide ($b' = 0))
          let hbz : Q($b' = 0) ← Lean.Meta.mkAppM ``of_decide_eq_true #[pf]
          let hb0 : Q($b = 0) := q(($hb).trans $hbz)
          return ⟨v.tBr, mkIteEqLeft v hb0⟩
        else
          let ⟨m, hm⟩ ← simplifyNat q(max $a' $b')
          let pf ← Lean.Meta.mkEqRefl q(decide ($b' ≠ 0))
          let hne' : Q($b' ≠ 0) ← Lean.Meta.mkAppM ``of_decide_eq_true #[pf]
          let hne : Q($b ≠ 0) := q(fun h0 => $hne' (($hb).symm.trans h0))
          let hmax : Q(max $a $b = $m) := q((congr (congrArg max $ha) $hb).trans $hm)
          let h := Lean.mkAppN (.const ``Eq.trans [Lean.Level.one])
            #[v.alpha, e, v.eBr, m, mkIteEqRight v hne, hmax]
          return ⟨m, h⟩
    if let some (x, m) := matchAddPure? b' then
      if (← closedNatLit? m) == some 1 then
        have : $b' =Q $x + 1 := .unsafeIntro
        let ⟨m', hm⟩ ← simplifyNat q(max $a' $b')
        let hne : Q($b ≠ 0) := q(fun h0 => Nat.add_one_ne_zero $x (($hb).symm.trans h0))
        let hmax : Q(max $a $b = $m') := q((congr (congrArg max $ha) $hb).trans $hm)
        let h := Lean.mkAppN (.const ``Eq.trans [Lean.Level.one])
          #[v.alpha, e, v.eBr, m', mkIteEqRight v hne, hmax]
        return ⟨m', h⟩
    if let some x := matchSuccPure? b' then
      have : $b' =Q Nat.succ $x := .unsafeIntro
      let ⟨m', hm⟩ ← simplifyNat q(max $a' $b')
      let hne : Q($b ≠ 0) := q(fun h0 => Nat.succ_ne_zero $x (($hb).symm.trans h0))
      let hmax : Q(max $a $b = $m') := q((congr (congrArg max $ha) $hb).trans $hm)
      let h := Lean.mkAppN (.const ``Eq.trans [Lean.Level.one])
        #[v.alpha, e, v.eBr, m', mkIteEqRight v hne, hmax]
      return ⟨m', h⟩
    return ⟨e, q(rfl)⟩
  else
    return ⟨e, q(rfl)⟩

end SynthLean

-- /-- Hacks to use during development:
-- `as_aux_lemma` blocks are not elaborated and kernel typechecking is off,
-- speeding up interactive feedback. -/
-- -- FIXME: make `as_aux_lemma` or general `by` elaboration async for lower interaction latency.
-- macro_rules
--   | `(tactic| as_aux_lemma => $s:tacticSeq) => `(tactic| sorry)
-- set_option linter.unusedTactic false
-- set_option linter.unreachableTactic false
-- set_option debug.skipKernelTC true
