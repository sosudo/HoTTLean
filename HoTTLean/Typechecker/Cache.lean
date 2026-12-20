import Lean

namespace SynthLean
namespace TypecheckerM
open Lean

/-- Per-run memoization tables for `TypecheckerM`. Caches omit `lctx` from keys, so a single
`TypecheckerM.run` must stay in a fixed local context (do not cross `withLocalDecl`). -/
structure Caches where
  checkTp : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq) Expr := {}
  checkTm : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq) Expr := {}
  synthTm : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  equateTp : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq) Expr := {}
  equateTm :
    Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq)
      Expr := {}
  equateNeutTm : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq) Expr := {}
  evalTp : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalTm : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalValTp : Std.HashMap (ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalValTm : Std.HashMap (ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalNeutTm : Std.HashMap (ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalClosTp : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  forceClosTp :
    Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalClos₂Tp :
    Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq)
      (Expr × Expr) := {}
  forceClos₂Tp :
    Std.HashMap
      (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq)
      (Expr × Expr) := {}
  evalClosTm : Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  forceClosTm :
    Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalEl : Std.HashMap (ExprStructEq) (Expr × Expr) := {}
  evalApp : Std.HashMap (ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalFst : Std.HashMap (ExprStructEq) (Expr × Expr) := {}
  evalSnd : Std.HashMap (ExprStructEq) (Expr × Expr) := {}
  evalIdRec :
    Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalSynthLvl : Std.HashMap (ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  evalSynthLvlFast : Std.HashMap (ExprStructEq × ExprStructEq) (Expr × Expr) := {}
  lookupAxiom :
    Std.HashMap (ExprStructEq × ExprStructEq) (Sum (Expr × Expr × Expr) Expr) := {}
  checkAxiomsLe : Std.HashMap (ExprStructEq × ExprStructEq) Expr := {}
  getAxiomsUMaxEq : Std.HashMap ExprStructEq (Expr × Expr) := {}
  proveNameEq? : Std.HashMap (ExprStructEq × ExprStructEq) (Option Expr) := {}
  proveNameNe : Std.HashMap (ExprStructEq × ExprStructEq) (Option Expr) := {}
  proveExprEq? : Std.HashMap (ExprStructEq × ExprStructEq) (Option Expr) := {}
  proveCompatEq :
    Std.HashMap
      (ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq × ExprStructEq)
      (Option Expr) := {}
  simplifyNat : Std.HashMap ExprStructEq (Expr × Expr) := {}
  proveLeMax? : Std.HashMap (ExprStructEq × ExprStructEq) (Option Expr) := {}
  equateNat : Std.HashMap (ExprStructEq × ExprStructEq) Expr := {}
  ltNat : Std.HashMap (ExprStructEq × ExprStructEq) Expr := {}
  leNat : Std.HashMap (ExprStructEq × ExprStructEq) Expr := {}

end TypecheckerM

abbrev TypecheckerM := StateRefT TypecheckerM.Caches Lean.MetaM

def eventually {α : Type} {m : Type → Type} [Monad m] (f : α → m Unit) (x : m α) : m α := do
  let a ← x
  f a
  return a

def TypecheckerM.run {α : Type} (x : TypecheckerM α) : Lean.MetaM α :=
  x.run' {}

end SynthLean
