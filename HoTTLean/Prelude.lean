/-! ## SynthLean prelude

The prelude of every SynthLean theory.

This imports the default Lean prelude,
including definitions that we don't support (e.g. `Prop`-valued `Eq`),
because it's difficult to make Lean function without that. -/

universe u

/-- The identity type. -/
inductive Identity {α : Type u} : α → α → Type u where
  | refl (a : α) : Identity a a

namespace Identity

@[match_pattern] def rfl {α : Type u} {a : α} : Identity a a :=
  Identity.refl a

@[symm] noncomputable def symm {α : Type u} {a b : α} (h : Identity a b) : Identity b a :=
  h.rec .rfl

noncomputable def trans {α : Type u} {a b c : α} (h₁ : Identity a b) (h₂ : Identity b c) :
    Identity a c :=
  h₂.rec h₁

end Identity

-- Universe-polymorphic support for `sorry`.
namespace SynthLean
axiom sorryAx (A : Type u) : A
end SynthLean
