import Mathlib.Data.Part
import Lean.Meta.Tactic

/-! ## `Part` membership automation

Kernel-sound tactics for reasoning with `Mathlib.Data.Part` membership hypotheses. -/

namespace SynthLean
open Lean Elab Meta Tactic

/-- Extract `(p, a)` if `e` has the form `a ∈ p` where `p : Part _`. -/
private def matchPartMem? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  let e ← whnfR e
  let_expr Membership.mem _ _ _ p a := e | return none
  let pTy ← whnf (← inferType p)
  let_expr Part _ := pTy | return none
  return some (p, a)

/-- Check whether `e1` and `e2` are already the same free variable or syntactically equal. -/
private def sameTerm (e1 e2 : Expr) : Bool :=
  if e1.isFVar && e2.isFVar then
    e1.fvarId! == e2.fvarId!
  else
    e1 == e2

/-- Try to eliminate one pair of hypotheses `h₁ : a ∈ p` and `h₂ : b ∈ p` using
`Part.mem_unique` and `substCore`. Returns `true` if the main goal changed. -/
def partUniqueStep : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  let mut entries : Array (FVarId × Expr × Expr) := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if let some (p, a) ← matchPartMem? decl.type then
      entries := entries.push (decl.fvarId, p, a)
  let saved ← saveState
  for i in [:entries.size] do
    let (id1, p1, a1) := entries[i]!
    for j in [i + 1:entries.size] do
      let (id2, p2, a2) := entries[j]!
      if sameTerm a1 a2 then continue
      if !a1.isFVar && !a2.isFVar then continue
      let sameP ← withoutModifyingState do
        isDefEq p1 p2
      if !sameP then continue
      let ok ← withoutRecover do
        try
          let pf ← mkAppM ``Part.mem_unique #[mkFVar id1, mkFVar id2]
          let eqTy ← inferType pf
          let eqName ← mkFreshUserName `h_part_eq
          let g ← getMainGoal
          let g' ← g.assert eqName eqTy pf
          let (hEq, g'') ← g'.intro1P
          -- Prefer eliminating the later fvar when both sides are fvars.
          let firstSymm := !a2.isFVar
          let eliminated? ← try
            let (_, gNew) ← substCore g'' hEq (symm := firstSymm)
            pure (some gNew)
          catch _ =>
            try
              let (_, gNew) ← substCore g'' hEq (symm := !firstSymm)
              pure (some gNew)
            catch _ =>
              pure none
          match eliminated? with
          | some gNew =>
            replaceMainGoal [gNew]
            pure true
          | none =>
            restoreState saved
            pure false
        catch _ =>
          restoreState saved
          pure false
      if ok then return true
  return false

/-- Repeatedly find pairs of local hypotheses `h₁ : a ∈ p` and `h₂ : b ∈ p` for the same
`Part` computation `p` (with at least one side a free variable) and eliminate `a = b` via
`Part.mem_unique` and `substCore`. -/
scoped elab "part_unique" : tactic => do
  let mut progress := false
  for _ in [:64] do
    if ← partUniqueStep then
      progress := true
    else
      break
  if !progress then
    throwError "part_unique: no eliminable `a ∈ p`, `b ∈ p` pair found"

end SynthLean
