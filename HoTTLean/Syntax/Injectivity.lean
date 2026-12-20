import HoTTLean.Syntax.EqCtx

namespace SynthLean

variable {χ : Type*} {E : Axioms χ}

/-! ## Injectivity of type formers

We conjecture that the axioms below are provable.
Proofs of these properties for very similar systems exist in the literature.
-/

/-- Injectivity of Π types. -/
axiom EqTp.inv_pi {Γ A B A' B' l₀} : E ∣ Γ ⊢[l₀] .pi A B ≡ .pi A' B' →
    ∃ l₁ l₂, l₀ = max l₁ l₂ ∧
    (E ∣ Γ ⊢[l₁] A ≡ A') ∧ (E ∣ (A, l₁) :: Γ ⊢[l₂] B ≡ B')

/-- Injectivity of Σ types. -/
axiom EqTp.inv_sigma {Γ A B A' B' l₀} :
    E ∣ Γ ⊢[l₀] .sigma A B ≡ .sigma A' B' →
    ∃ l₁ l₂, l₀ = max l₁ l₂ ∧
    (E ∣ Γ ⊢[l₁] A ≡ A') ∧ (E ∣ (A, l₁) :: Γ ⊢[l₂] B ≡ B')

/-- Injectivity of Id types. -/
axiom EqTp.inv_Id {Γ A A' t u t' u' l₀} :
    E ∣ Γ ⊢[l₀] .Id A t u ≡ .Id A' t' u' →
    (E ∣ Γ ⊢[l₀] A ≡ A') ∧ (E ∣ Γ ⊢[l₀] t ≡ t' : A) ∧ (E ∣ Γ ⊢[l₀] u ≡ u' : A)

end SynthLean
