import HoTTLean.Syntax.Synth

namespace SynthLean

variable {χ : Type*} {E : Axioms χ}

theorem isClosed_all :
    (∀ {Γ l A}, E ∣ Γ ⊢[l] A → A.isClosed Γ.length) ∧
    (∀ {Γ l A t}, E ∣ Γ ⊢[l] t : A → t.isClosed Γ.length) := by
  mutual_induction WfTp
  case bvar =>
    intros; rename_i lk _
    simp [Expr.isClosed, lk.lt_length]
  all_goals grind [Expr.isClosed]

theorem WfTp.isClosed {l A} : E ∣ [] ⊢[l] A → A.isClosed := isClosed_all.1
theorem WfTm.isClosed {l A t} : E ∣ [] ⊢[l] t : A → t.isClosed := isClosed_all.2

/-! ## Axiom environments -/

namespace Axioms

def empty (χ) (uMax : Nat := 0) : Axioms χ := ⟨uMax, fun _ => none⟩

theorem empty_wf (χ) (uMax : Nat := 0) : (empty χ uMax).Wf := nofun

open Classical

instance : LE (Axioms χ) where
  le E E' := E.uMax ≤ E'.uMax ∧ ∀ ⦃c p⦄, (E c) = some p → (E' c) = some p

instance : Std.Refl (· ≤ · : Axioms χ → Axioms χ → Prop) where
  refl _ := ⟨Nat.le_refl _, fun _ _ h => h⟩

instance : IsTrans (Axioms χ) (· ≤ ·) where
  trans _ _ _ h h' := ⟨Nat.le_trans h.1 h'.1, fun _ _ Ec => h'.2 (h.2 Ec)⟩

theorem empty_le {uMax : Nat} (E : Axioms χ) (h : uMax ≤ E.uMax) : empty χ uMax ≤ E :=
  ⟨h, nofun⟩

/-- Raise the universe bound of `E` to at least `u`. -/
def withUMax (E : Axioms χ) (u : Nat) : Axioms χ :=
  ⟨max E.uMax u, E.map⟩

theorem le_withUMax (E : Axioms χ) (u : Nat) : E ≤ E.withUMax u :=
  ⟨Nat.le_max_left _ _, fun _ _ h => h⟩

noncomputable def snoc (E : Axioms χ)
    (l : Nat) (c : χ) (A : Expr χ) (A_cl : A.isClosed) : Axioms χ :=
  ⟨E.uMax, fun d => if d = c then some ⟨(A, l), A_cl⟩ else E d⟩

@[simp]
theorem snoc_uMax (E : Axioms χ) (l c A A_cl) :
    (E.snoc l c A A_cl).uMax = E.uMax := rfl

@[simp]
theorem snoc_get (E : Axioms χ) (l c A A_cl) :
    E.snoc l c A A_cl c = some ⟨(A, l), A_cl⟩ := by
  simp [snoc]

theorem le_snoc {E E' : Axioms χ} (le : E ≤ E') (l c A A_cl) (Ec : E c = none) :
    E ≤ E'.snoc l c A A_cl := by
  refine ⟨le.1, fun d Al Ed => ?_⟩
  have : d ≠ c := by grind
  simpa [snoc, this, ↓reduceIte] using le.2 Ed

theorem le_snoc_self (E : Axioms χ) (l c A A_cl) (Ec : E c = none) :
    E ≤ E.snoc l c A A_cl :=
  le_snoc (refl _) l c A A_cl Ec

theorem le_snoc_self_of_eq (E : Axioms χ) (l c A A_cl)
    (hcompat : ∀ p, E c = some p → p.val = (A, l)) :
    E ≤ E.snoc l c A A_cl := by
  refine ⟨Nat.le_refl _, fun d p Ed => ?_⟩
  by_cases eq : d = c
  · subst eq
    have : p = ⟨(A, l), A_cl⟩ := Subtype.ext (hcompat p Ed)
    simp [snoc, this]
  · simp [snoc, eq, Ed]

theorem snoc_le {E E' : Axioms χ} (le : E ≤ E') (l c A A_cl)
    (E'c : E' c = some ⟨(A, l), A_cl⟩) :
    E.snoc l c A A_cl ≤ E' := by
  refine ⟨le.1, fun d Al Ed => ?_⟩
  by_cases eq : d = c
  . cases eq; convert E'c using 2; simpa [snoc] using Ed.symm
  . simp only [snoc, eq, ↓reduceIte] at Ed; exact le.2 Ed

theorem of_le_all {E E' : Axioms χ} (le : E ≤ E') :
    (∀ {Γ}, WfCtx E Γ → WfCtx E' Γ) ∧
    (∀ {Γ l A}, E ∣ Γ ⊢[l] A → E' ∣ Γ ⊢[l] A) ∧
    (∀ {Γ l A B}, E ∣ Γ ⊢[l] A ≡ B → E' ∣ Γ ⊢[l] A ≡ B) ∧
    (∀ {Γ l A t}, E ∣ Γ ⊢[l] t : A → E' ∣ Γ ⊢[l] t : A) ∧
    (∀ {Γ l A t u}, E ∣ Γ ⊢[l] t ≡ u : A → E' ∣ Γ ⊢[l] t ≡ u : A) := by
  have hu : E.uMax ≤ E'.uMax := le.1
  mutual_induction WfCtx
  case ax =>
    intros; rename_i Ec _ Γ ihA
    apply WfTm.ax Γ (le.2 Ec) ihA
  case univ =>
    intros
    exact WfTp.univ (by assumption) (Nat.lt_of_lt_of_le (by assumption) hu)
  case el_code =>
    intros
    exact EqTp.el_code (Nat.lt_of_lt_of_le (by assumption) hu) (by assumption)
  case code =>
    intros
    exact WfTm.code (Nat.lt_of_lt_of_le (by assumption) hu) (by assumption)
  case cong_code =>
    intros
    exact EqTm.cong_code (Nat.lt_of_lt_of_le (by assumption) hu) (by assumption)
  grind_cases

end Axioms

theorem WfCtx.of_axioms_le {E E' : Axioms χ} {Γ} (le : E ≤ E') (Γwf : WfCtx E Γ) :
    WfCtx E' Γ :=
  Axioms.of_le_all le |>.1 Γwf

theorem WfTp.of_axioms_le {E E' : Axioms χ} {Γ A l} (le : E ≤ E') (ΓA : E ∣ Γ ⊢[l] A) :
    E' ∣ Γ ⊢[l] A :=
  Axioms.of_le_all le |>.2.1 ΓA

theorem EqTp.of_axioms_le {E E' : Axioms χ} {Γ A B l} (le : E ≤ E') (ΓAB : E ∣ Γ ⊢[l] A ≡ B) :
    E' ∣ Γ ⊢[l] A ≡ B :=
  Axioms.of_le_all le |>.2.2.1 ΓAB

theorem WfTm.of_axioms_le {E E' : Axioms χ} {Γ A t l} (le : E ≤ E') (Γt : E ∣ Γ ⊢[l] t : A) :
    E' ∣ Γ ⊢[l] t : A :=
  Axioms.of_le_all le |>.2.2.2.1 Γt

theorem EqTm.of_axioms_le {E E' : Axioms χ} {Γ A t u l} (le : E ≤ E') (Γtu : E ∣ Γ ⊢[l] t ≡ u : A) :
    E' ∣ Γ ⊢[l] t ≡ u : A :=
  Axioms.of_le_all le |>.2.2.2.2 Γtu

theorem Axioms.Wf.withUMax {E : Axioms χ} (Ewf : E.Wf) (u : Nat) :
    (E.withUMax u).Wf :=
  fun _ _ h => (Ewf h).of_axioms_le (E.le_withUMax u)

theorem Axioms.Wf.snoc {E : Axioms χ} {A l}
    (Ewf : E.Wf) (c : χ) (Awf : E ∣ [] ⊢[l] A) (Ec : E c = none) :
    (E.snoc l c A Awf.isClosed).Wf := by
  intro d Al Ed
  simp only [Axioms.snoc] at Ed
  have le := E.le_snoc_self l c A Awf.isClosed Ec
  by_cases eq : d = c <;> simp only [eq, ↓reduceIte] at Ed
  . cases Ed
    exact Awf.of_axioms_le le
  . exact (Ewf Ed).of_axioms_le le

theorem Axioms.Wf.snoc_of_eq {E : Axioms χ} {A l}
    (Ewf : E.Wf) (c : χ) (Awf : E ∣ [] ⊢[l] A)
    (hcompat : ∀ p, E c = some p → p.val = (A, l)) :
    (E.snoc l c A Awf.isClosed).Wf := by
  intro d Al Ed
  simp only [Axioms.snoc] at Ed
  have le := E.le_snoc_self_of_eq l c A Awf.isClosed hcompat
  by_cases eq : d = c <;> simp only [eq, ↓reduceIte] at Ed
  · cases Ed
    exact Awf.of_axioms_le le
  · exact (Ewf Ed).of_axioms_le le

end SynthLean
