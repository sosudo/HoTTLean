import Mathlib.Tactic.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.SimpRw
import HoTTLean.Syntax.Typing
import HoTTLean.Tactic.MutualInduction
import HoTTLean.Tactic.GrindCases

namespace SynthLean

variable {χ : Type*} {E : Axioms χ} {Θ Δ Γ : Ctx χ}
  {A A' B B' t t' b b' u u' : Expr χ} {σ σ' σ'' : Nat → Expr χ} {ξ ξ' : Nat → Nat}
  {i l l' : Nat}

/-! ## Universe level bounds -/

attribute [local grind cases] Lookup in
theorem le_univMax_all :
    (∀ {Γ}, WfCtx E Γ → ∀ {A i l}, Lookup Γ i A l → l ≤ univMax) ∧
    (∀ {Γ l A}, E ∣ Γ ⊢[l] A → l ≤ univMax) ∧
    (∀ {Γ l A B}, E ∣ Γ ⊢[l] A ≡ B → l ≤ univMax) ∧
    (∀ {Γ l A t}, E ∣ Γ ⊢[l] t : A → l ≤ univMax) ∧
    (∀ {Γ l A t u}, E ∣ Γ ⊢[l] t ≡ u : A → l ≤ univMax) := by
  mutual_induction WfCtx
  -- I ❤ grind and omega
  all_goals first | omega | try grind

theorem WfCtx.le_univMax_of_lookup : WfCtx E Γ → Lookup Γ i A l → l ≤ univMax :=
  fun h h' => le_univMax_all.1 h h'

theorem EqTp.le_univMax : E ∣ Γ ⊢[l] A ≡ B → l ≤ univMax :=
  le_univMax_all.2.2.1

theorem WfTp.le_univMax : E ∣ Γ ⊢[l] A → l ≤ univMax :=
  le_univMax_all.2.1

theorem WfTm.le_univMax : E ∣ Γ ⊢[l] t : A → l ≤ univMax :=
  le_univMax_all.2.2.2.1

theorem EqTm.le_univMax : E ∣ Γ ⊢[l] t ≡ u : A → l ≤ univMax :=
  le_univMax_all.2.2.2.2

/-! ## Admissibility of renaming -/

/-- The renaming `ξ : Δ ⟶ Γ` is well-formed.

This notion is only useful as an intermediate step
in establishing admissibility of substitution.
After that, use `WfSb` and `EqSb`. -/
@[irreducible]
def WfRen (Δ : Ctx χ) (ξ : Nat → Nat) (Γ : Ctx χ) :=
  ∀ {i A l}, Lookup Γ i A l → Lookup Δ (ξ i) (A.rename ξ) l

namespace WfRen

theorem lookup : WfRen Δ ξ Γ → Lookup Γ i A l → Lookup Δ (ξ i) (A.rename ξ) l := by
  unfold WfRen; intro h; exact h

theorem id (Γ : Ctx χ) : WfRen Γ id Γ := by
  unfold WfRen; intro _ _ _ lk; exact autosubst% lk

theorem wk (Γ : Ctx χ) (A l) : WfRen ((A,l) :: Γ) Nat.succ Γ := by
  unfold WfRen; intro _ _ _ lk
  exact autosubst% Lookup.succ _ lk

theorem comp : WfRen Θ ξ Δ → WfRen Δ ξ' Γ → WfRen Θ (ξ ∘ ξ') Γ := by
  unfold WfRen; intro wf wf' i A l lk
  have h := wf (wf' lk)
  have e : (A.rename ξ').rename ξ = A.rename (ξ ∘ ξ') := by autosubst
  simpa only [e, Function.comp_apply] using h

theorem upr : WfRen Δ ξ Γ → WfRen ((A.rename ξ, l) :: Δ) (Expr.upr ξ) ((A, l) :: Γ) := by
  unfold WfRen; intro wf _ _ _ lk
  cases lk
  · rw [show (A.subst Expr.wk).rename (Expr.upr ξ) = (A.rename ξ).subst Expr.wk by autosubst]
    apply Lookup.zero
  · rename_i A _ lk
    rw [show (A.subst Expr.wk).rename (Expr.upr ξ) = (A.rename ξ).subst Expr.wk by autosubst]
    apply Lookup.succ _ (wf lk)

end WfRen

attribute [local grind ←] WfCtx.snoc WfRen.upr in
theorem rename_all :
    (∀ {Γ l A}, E ∣ Γ ⊢[l] A →
      ∀ {Δ ξ}, WfCtx E Δ → WfRen Δ ξ Γ → E ∣ Δ ⊢[l] A.rename ξ) ∧
    (∀ {Γ l A B}, E ∣ Γ ⊢[l] A ≡ B →
      ∀ {Δ ξ}, WfCtx E Δ → WfRen Δ ξ Γ → E ∣ Δ ⊢[l] A.rename ξ ≡ B.rename ξ) ∧
    (∀ {Γ l A t}, E ∣ Γ ⊢[l] t : A →
      ∀ {Δ ξ}, WfCtx E Δ → WfRen Δ ξ Γ → E ∣ Δ ⊢[l] t.rename ξ : A.rename ξ) ∧
    (∀ {Γ l A t u}, E ∣ Γ ⊢[l] t ≡ u : A →
      ∀ {Δ ξ}, WfCtx E Δ → WfRen Δ ξ Γ → E ∣ Δ ⊢[l] t.rename ξ ≡ u.rename ξ : A.rename ξ) := by
  -- `grind` will pick this up to simplify goals.
  have ih_subst (B a : Expr χ) (ξ) :
      (B.subst a.toSb).rename ξ = (B.rename (Expr.upr ξ)).subst (a.rename ξ).toSb := by autosubst
  mutual_induction WfCtx
  all_goals (try dsimp only); try intros
  all_goals try simp only [Expr.rename, ih_subst] at *; clear ih_subst
  -- Cases that don't go through by `grind_cases`.
  case ax p _ Ec _ _ ihA _ _ Δ ξ =>
    have := ihA Δ ξ
    simp only [Expr.rename_eq_subst_ofRen, Expr.subst_of_isClosed _ p.2.1] at this ⊢
    apply WfTm.ax Δ Ec this
  case bvar ξ => apply WfTm.bvar _ (ξ.lookup _) <;> assumption
  case fst' =>
    rename_i ihA ihB ihp _ _ Δ ξ
    exact WfTm.fst' (ihA Δ ξ) (ihB (Δ.snoc (ihA Δ ξ)) ξ.upr) (ihp Δ ξ)
  case fst_pair' =>
    rename_i ihA ihB iht _ _ Δ ξ ihu
    exact EqTm.fst_pair' (ihA Δ ξ) (ihB (Δ.snoc (ihA Δ ξ)) ξ.upr) (iht Δ ξ) (ihu Δ ξ)
  case cong_fst' =>
    rename_i ihA ihAA' ihBB' ihpp _ _ Δ ξ
    exact EqTm.cong_fst' (ihA Δ ξ) (ihAA' Δ ξ) (ihBB' (Δ.snoc (ihA Δ ξ)) ξ.upr) (ihpp Δ ξ)
  case lam_app' =>
    convert EqTm.lam_app' .. using 1
    · congr 2 <;> autosubst
    all_goals grind
  -- FIXME: automation fails completely on idRec
  case idRec' ihA iht ihC ihr ihu ihh _ _ Δ ξ =>
    have ΔA := ihA Δ ξ
    convert have ΔAI := ?ΔAI; WfTm.idRec' ΔA _ (ihC ΔAI ?ξuu) _ _ _ using 1
    · autosubst
    case ΔAI =>
      have := Δ.snoc ΔA
      apply this.snoc
      have x := WfTm.bvar this (.zero ..)
      exact autosubst% WfTp.Id'
        (ihA this (WfRen.wk .. |>.comp ξ))
        (iht this (WfRen.wk .. |>.comp ξ))
        (autosubst% x)
    case ξuu =>
      convert ξ.upr.upr using 1
      congr 3 <;> autosubst
    · grind
    · exact autosubst% (ihr Δ ξ)
    all_goals grind
  case cong_idRec' ihA iht ihtt ihC ihr ihu ihh _ _ Δ ξ =>
    have ΔA := ihA Δ ξ
    convert have ΔAI := ?ΔAI; EqTm.cong_idRec' ΔA (iht Δ ξ) _ (ihC ΔAI ?ξuu) ?ξr _ _ using 1
    · autosubst
    case ΔAI =>
      have := Δ.snoc ΔA
      apply this.snoc
      have x := WfTm.bvar this (.zero ..)
      exact autosubst% WfTp.Id'
        (ihA this (WfRen.wk .. |>.comp ξ))
        (iht this (WfRen.wk .. |>.comp ξ))
        (autosubst% x)
    case ξuu =>
      convert ξ.upr.upr using 1
      congr 3 <;> autosubst
    case ξr =>
      exact autosubst% (ihr Δ ξ)
    all_goals grind
  case idRec_refl' ihA iht ihC ihr _ _ Δ ξ =>
    have ΔA := ihA Δ ξ
    convert have ΔAI := ?ΔAI; EqTm.idRec_refl' ΔA (iht Δ ξ) (ihC ΔAI ?ξuu) _ using 1
    · autosubst
    case ΔAI =>
      have := Δ.snoc ΔA
      apply this.snoc
      have x := WfTm.bvar this (.zero ..)
      exact autosubst% WfTp.Id'
        (ihA this (WfRen.wk .. |>.comp ξ))
        (iht this (WfRen.wk .. |>.comp ξ))
        (autosubst% x)
    case ξuu =>
      convert ξ.upr.upr using 1
      congr 3 <;> autosubst
    · exact autosubst% (ihr Δ ξ)
  -- Run automation last to save on failed solution attempts.
  grind_cases

/-! ## Lookup well-formedness -/

theorem WfCtx.lookup_wf : WfCtx E Γ → Lookup Γ i A l → E ∣ Γ ⊢[l] A := by
  intro Γwf lk
  induction lk
  · rcases Γwf with _ | ⟨Γ, A⟩
    rw [← Expr.ofRen_succ, ← Expr.rename_eq_subst_ofRen]
    exact rename_all.1 A (Γ.snoc A) (WfRen.wk _ _ _)
  · rename_i ih
    rcases Γwf with _ | ⟨Γ, B⟩
    rw [← Expr.ofRen_succ, ← Expr.rename_eq_subst_ofRen]
    exact rename_all.1 (ih Γ) (Γ.snoc B) (WfRen.wk _ _ _)

/-! ## Admissibility of substitution -/

/-- The substitutions `σ σ' : Δ ⟶ Γ` are judgmentally equal.

This is a functional definition similar to that in the Autosubst paper,
but with a lot of preservation data added
so that we can use this before proving admissibility of substitution and inversion.

The additional data is an implementation detail;
`EqSb` should not be unfolded outside of this module.

A common alternative is to use an inductive characterization. -/
@[irreducible]
def EqSb (E : Axioms χ) (Δ : Ctx χ) (σ σ' : Nat → Expr χ) (Γ : Ctx χ) :=
  WfCtx E Δ ∧ WfCtx E Γ ∧
    ∀ {i A l}, Lookup Γ i A l →
      (E ∣ Δ ⊢[l] A.subst σ) ∧ (E ∣ Δ ⊢[l] A.subst σ') ∧ (E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ') ∧
      (E ∣ Δ ⊢[l] σ i : A.subst σ) ∧ (E ∣ Δ ⊢[l] σ' i : A.subst σ') ∧
      (E ∣ Δ ⊢[l] σ i ≡ σ' i : A.subst σ)

/-- The substitution `σ : Δ ⟶ Γ` is well-formed. -/
@[irreducible]
def WfSb (E : Axioms χ) (Δ : Ctx χ) (σ : Nat → Expr χ) (Γ : Ctx χ) := EqSb E Δ σ σ Γ

namespace EqSb

theorem refl : WfSb E Δ σ Γ → EqSb E Δ σ σ Γ := by
  unfold WfSb EqSb; grind

theorem symm : EqSb E Δ σ σ' Γ → EqSb E Δ σ' σ Γ := by
  unfold EqSb; grind [EqTp.symm_tp, EqTm.symm_tm', EqTm.conv_eq]

theorem trans : EqSb E Δ σ σ' Γ → EqSb E Δ σ' σ'' Γ → EqSb E Δ σ σ'' Γ := by
  unfold EqSb
  intro h h'
  refine ⟨h.1, h.2.1, fun lk => ?_⟩
  replace h := h.2.2 lk
  replace h' := h'.2.2 lk
  grind [EqTp.symm_tp, EqTp.trans_tp, EqTm.trans_tm', EqTm.conv_eq]

theorem lookup : EqSb E Δ σ σ' Γ → Lookup Γ i A l →
    E ∣ Δ ⊢[l] σ i ≡ σ' i : A.subst σ := by
  unfold EqSb; grind

theorem wf_dom : EqSb E Δ σ σ' Γ → WfCtx E Δ := by
  unfold EqSb; intro h; exact h.1

theorem wf_cod : EqSb E Δ σ σ' Γ → WfCtx E Γ := by
  unfold EqSb; intro h; exact h.2.1

theorem wf_left : EqSb E Δ σ σ' Γ → WfSb E Δ σ Γ := by
  unfold WfSb; intro h; exact h.trans h.symm

theorem wf_right : EqSb E Δ σ σ' Γ → WfSb E Δ σ' Γ := by
  unfold WfSb; intro h; exact h.symm.trans h

end EqSb

namespace WfSb

theorem eq_self : WfSb E Δ σ Γ → EqSb E Δ σ σ Γ :=
  fun h => .refl h

theorem ofRen : WfCtx E Δ → WfCtx E Γ → WfRen Δ ξ Γ → WfSb E Δ (Expr.ofRen χ ξ) Γ := by
  unfold WfSb EqSb
  intro Δ Γ ξ
  refine ⟨Δ, Γ, fun lk => ?_⟩
  simp only [← Expr.rename_eq_subst_ofRen]
  refine ⟨?A, ?A, EqTp.refl_tp ?A, ?i, ?i, EqTm.refl_tm ?i⟩
  · exact Δ.lookup_wf (ξ.lookup lk)
  · exact WfTm.bvar Δ (ξ.lookup lk)

theorem id : WfCtx E Γ → WfSb E Γ Expr.bvar Γ :=
  fun h => ofRen h h (WfRen.id _)

theorem lookup : WfSb E Δ σ Γ → Lookup Γ i A l → E ∣ Δ ⊢[l] σ i : A.subst σ := by
  unfold WfSb EqSb; grind

theorem wf_dom : WfSb E Δ σ Γ → WfCtx E Δ := by
  unfold WfSb; intro h; exact h.wf_dom

theorem wf_cod : WfSb E Δ σ Γ → WfCtx E Γ := by
  unfold WfSb; intro h; exact h.wf_cod

end WfSb

/- Like the primed typing rules,
notions defined in this namespace are suboptimal:
they include tons of redundant assumptions
needed to make the main induction go through.

After substitution and inversion,
we can define better versions with fewer arguments. -/
namespace SubstProof

theorem tp_wk : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l'] B →
    E ∣ (A, l) :: Γ ⊢[l'] B.subst Expr.wk :=
  fun Γ A B => autosubst% rename_all.1 B (Γ.snoc A) (WfRen.wk ..)

theorem eqTp_wk : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l'] B ≡ B' →
    E ∣ (A, l) :: Γ ⊢[l'] B.subst Expr.wk ≡ B'.subst Expr.wk :=
  fun Γ A BB' => autosubst% rename_all.2.1 BB' (Γ.snoc A) (WfRen.wk ..)

theorem tm_wk : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l'] b : B →
    E ∣ (A, l) :: Γ ⊢[l'] b.subst Expr.wk : B.subst Expr.wk :=
  fun Γ A b => autosubst% rename_all.2.2.1 b (Γ.snoc A) (WfRen.wk ..)

theorem eqTm_wk : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l'] b ≡ b' : B →
    E ∣ (A, l) :: Γ ⊢[l'] b.subst Expr.wk ≡ b'.subst Expr.wk : B.subst Expr.wk :=
  fun Γ A eq => autosubst% rename_all.2.2.2 eq (Γ.snoc A) (WfRen.wk ..)

theorem eqSb_snoc : EqSb E Δ σ σ' Γ →
    E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] A.subst σ → E ∣ Δ ⊢[l] A.subst σ' →
    E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ' →
    E ∣ Δ ⊢[l] t : A.subst σ → E ∣ Δ ⊢[l] t' : A.subst σ' → E ∣ Δ ⊢[l] t ≡ t' : A.subst σ →
    EqSb E Δ (Expr.snoc σ t) (Expr.snoc σ' t') ((A,l) :: Γ) := by
  unfold EqSb
  intro σσ' A; intros
  refine ⟨σσ'.1, σσ'.2.1.snoc A, fun lk => ?_⟩
  cases lk <;> (autosubst; grind)

theorem eqSb_toSb : WfCtx E Γ → E ∣ Γ ⊢[l] A →
    E ∣ Γ ⊢[l] t : A → E ∣ Γ ⊢[l] t' : A → E ∣ Γ ⊢[l] t ≡ t' : A →
    EqSb E Γ t.toSb t'.toSb ((A,l) :: Γ) := by
  intro Γ A t t' tt'
  apply eqSb_snoc (EqSb.refl <| WfSb.id Γ)
  all_goals (try autosubst); grind [EqTp.refl_tp]

theorem wfSb_snoc : WfSb E Δ σ Γ →
    E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] A.subst σ → E ∣ Δ ⊢[l] t : A.subst σ →
    WfSb E Δ (Expr.snoc σ t) ((A,l) :: Γ) :=
  fun h A Aσ t => eqSb_snoc (EqSb.refl h) A Aσ Aσ (EqTp.refl_tp Aσ) t t (EqTm.refl_tm t) |>.wf_left

theorem wfSb_toSb : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l] t : A →
    WfSb E Γ t.toSb ((A, l) :: Γ) :=
  fun Γ A t => by unfold WfSb; exact eqSb_toSb Γ A t t (EqTm.refl_tm t)

theorem eqSb_up : EqSb E Δ σ σ' Γ →
    E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] A.subst σ → E ∣ Δ ⊢[l] A.subst σ' →
    E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ' →
    EqSb E ((A.subst σ, l) :: Δ) (Expr.up σ) (Expr.up σ') ((A,l) :: Γ) := by
  unfold EqSb
  intro σσ' A Aσ Aσ' Aσeq
  have ΔAσ := σσ'.1.snoc Aσ
  refine ⟨ΔAσ, σσ'.2.1.snoc A, fun lk => ?_⟩
  cases lk
  · rw [Expr.up_eq_snoc σ, Expr.up_eq_snoc σ']
    repeat any_goals apply And.intro
    · exact autosubst% rename_all.1 Aσ ΔAσ (WfRen.wk ..)
    · exact autosubst% rename_all.1 Aσ' ΔAσ (WfRen.wk ..)
    · exact autosubst% rename_all.2.1 Aσeq ΔAσ (WfRen.wk ..)
    · exact autosubst% WfTm.bvar ΔAσ (Lookup.zero ..)
    · dsimp
      convert WfTm.conv (WfTm.bvar ΔAσ (Lookup.zero ..)) ?_
      exact autosubst% rename_all.2.1 Aσeq ΔAσ (WfRen.wk ..)
    · exact autosubst% EqTm.refl_tm (WfTm.bvar ΔAσ (Lookup.zero ..))
  next lk =>
    have := σσ'.2.2 lk
    repeat any_goals apply And.intro
    · exact autosubst% rename_all.1 this.1 ΔAσ (WfRen.wk ..)
    · exact autosubst% rename_all.1 this.2.1 ΔAσ (WfRen.wk ..)
    · exact autosubst% rename_all.2.1 this.2.2.1 ΔAσ (WfRen.wk ..)
    · convert rename_all.2.2.1 this.2.2.2.1 ΔAσ (WfRen.wk ..) using 1 <;>
        autosubst; rfl
    · convert autosubst% rename_all.2.2.1 this.2.2.2.2.1 ΔAσ (WfRen.wk ..) using 1 <;>
        autosubst; rfl
    · rw [Expr.up_eq_snoc σ, Expr.up_eq_snoc σ']
      convert rename_all.2.2.2 this.2.2.2.2.2 ΔAσ (WfRen.wk ..) using 1 <;>
        (autosubst; try rw [Expr.comp, Function.comp])

theorem wfSb_wk {Γ A l} : WfCtx E Γ → E ∣ Γ ⊢[l] A → WfSb E ((A,l) :: Γ) Expr.wk Γ :=
  fun h h' => WfSb.ofRen (h.snoc h') h (WfRen.wk ..)

theorem wfSb_up : WfSb E Δ σ Γ →
    E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] A.subst σ →
    WfSb E ((A.subst σ, l) :: Δ) (Expr.up σ) ((A,l) :: Γ) :=
  fun h A Aσ => eqSb_up (EqSb.refl h) A Aσ Aσ (EqTp.refl_tp Aσ) |>.wf_left

theorem Id_bvar : WfCtx E Γ → E ∣ Γ ⊢[l] A → E ∣ Γ ⊢[l] t : A →
    E ∣ (A, l) :: Γ ⊢[l] .Id (A.subst Expr.wk) (t.subst Expr.wk) (.bvar 0) :=
  fun Γ A t => WfTp.Id' (tp_wk Γ A A) (tm_wk Γ A t) (.bvar (Γ.snoc A) (.zero ..))

/-! ### Non-circular derivations of `cong_refl'` and `cong_pair'` (`#154`) -/

/-- Non-circular derivation of `EqTm.cong_refl'` using only `rename_all`, `lam'`, `app_lam'`,
`cong_app'`, and `cong_Id` (no universe bump). -/
theorem cong_refl_aux (hΓ : WfCtx E Γ) (hA : E ∣ Γ ⊢[l] A)
    (ht : E ∣ Γ ⊢[l] t : A) (ht' : E ∣ Γ ⊢[l] t' : A) (htt' : E ∣ Γ ⊢[l] t ≡ t' : A) :
    E ∣ Γ ⊢[l] .refl t ≡ .refl t' : .Id A t t := by
  have hΓA := hΓ.snoc hA
  have hAwk := tp_wk hΓ hA hA
  have hv0 : E ∣ (A, l) :: Γ ⊢[l] .bvar 0 : A.subst Expr.wk := .bvar hΓA (.zero ..)
  have hB : E ∣ (A, l) :: Γ ⊢[l] .Id (A.subst Expr.wk) (.bvar 0) (.bvar 0) := .Id' hAwk hv0 hv0
  have hb : E ∣ (A, l) :: Γ ⊢[l] .refl (.bvar 0) :
      .Id (A.subst Expr.wk) (.bvar 0) (.bvar 0) := .refl' hAwk hv0
  have hF : E ∣ Γ ⊢[max l l] .lam A (.refl (.bvar 0)) :
      .pi A (.Id (A.subst Expr.wk) (.bvar 0) (.bvar 0)) := .lam' hA hb
  have hId := WfTp.Id' hA ht ht
  have h1 : E ∣ Γ ⊢[l] .app (.Id (A.subst Expr.wk) (.bvar 0) (.bvar 0))
      (.lam A (.refl (.bvar 0))) t ≡ .refl t : .Id A t t := by
    exact autosubst% EqTm.app_lam' hA hB hb ht
  have h2 : E ∣ Γ ⊢[l] .app (.Id (A.subst Expr.wk) (.bvar 0) (.bvar 0))
      (.lam A (.refl (.bvar 0))) t ≡
      .app (.Id (A.subst Expr.wk) (.bvar 0) (.bvar 0))
      (.lam A (.refl (.bvar 0))) t' : .Id A t t := by
    exact autosubst% EqTm.cong_app' hA (.refl_tp hB) (.refl_tm hF) htt'
  have h3 : E ∣ Γ ⊢[l] .app (.Id (A.subst Expr.wk) (.bvar 0) (.bvar 0))
      (.lam A (.refl (.bvar 0))) t' ≡ .refl t' : .Id A t' t' := by
    exact autosubst% EqTm.app_lam' hA hB hb ht'
  have h3' := h3.conv_eq (.cong_Id (.refl_tp hA) (.symm_tm' hA htt') (.symm_tm' hA htt'))
  exact (h1.symm_tm' hId).trans_tm' hId (h2.trans_tm' hId h3')

/-- Second-component congruence for `Expr.pair` at fixed `B`, `t` (no universe bump). -/
theorem cong_pair_snd (hΓ : WfCtx E Γ) (hA : E ∣ Γ ⊢[l] A)
    (hB : E ∣ (A, l) :: Γ ⊢[l'] B) (hBt : E ∣ Γ ⊢[l'] B.subst t.toSb)
    (ht : E ∣ Γ ⊢[l] t : A) (hu : E ∣ Γ ⊢[l'] u : B.subst t.toSb)
    (hu' : E ∣ Γ ⊢[l'] u' : B.subst t.toSb) (huu' : E ∣ Γ ⊢[l'] u ≡ u' : B.subst t.toSb) :
    E ∣ Γ ⊢[max l l'] .pair B t u ≡ .pair B t u' : .sigma A B := by
  have hΓ₁ := hΓ.snoc hBt
  have hAwk := tp_wk hΓ hBt hA
  have hBwk : E ∣ (A.subst Expr.wk, l) :: (B.subst t.toSb, l') :: Γ ⊢[l']
      B.subst (Expr.up Expr.wk) := by
    have := rename_all.1 hB (hΓ₁.snoc hAwk) (autosubst% WfRen.upr (WfRen.wk Γ (B.subst t.toSb) l'))
    exact autosubst% this
  have htwk := tm_wk hΓ hBt ht
  have hv0 : E ∣ (B.subst t.toSb, l') :: Γ ⊢[l'] .bvar 0 :
      (B.subst (Expr.up Expr.wk)).subst (t.subst Expr.wk).toSb := by
    exact autosubst% WfTm.bvar hΓ₁ (.zero ..)
  have hSig : E ∣ (B.subst t.toSb, l') :: Γ ⊢[max l l']
      .sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)) := .sigma' hAwk hBwk
  have hb : E ∣ (B.subst t.toSb, l') :: Γ ⊢[max l l']
      .pair (B.subst (Expr.up Expr.wk)) (t.subst Expr.wk) (.bvar 0) :
      .sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)) := .pair' hAwk hBwk htwk hv0
  have hF : E ∣ Γ ⊢[max l' (max l l')]
      .lam (B.subst t.toSb)
        (.pair (B.subst (Expr.up Expr.wk)) (t.subst Expr.wk) (.bvar 0)) :
      .pi (B.subst t.toSb)
        (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk))) := .lam' hBt hb
  have hSigΓ := WfTp.sigma' hA hB
  have h1 := EqTm.app_lam' hBt hSig hb hu
  have h2 := EqTm.cong_app' hBt (.refl_tp hSig) (.refl_tm hF) huu'
  have h3 := EqTm.app_lam' hBt hSig hb hu'
  have h1' : E ∣ Γ ⊢[max l l']
      .app (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
        (.lam (B.subst t.toSb)
          (.pair (B.subst (Expr.up Expr.wk)) (t.subst Expr.wk) (.bvar 0))) u ≡
      .pair B t u : .sigma A B := by
    convert h1 using 1 <;> (simp only [Expr.subst]; try congr 1) <;> autosubst
  have h2' : E ∣ Γ ⊢[max l l']
      .app (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
        (.lam (B.subst t.toSb)
          (.pair (B.subst (Expr.up Expr.wk)) (t.subst Expr.wk) (.bvar 0))) u ≡
      .app (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
        (.lam (B.subst t.toSb)
          (.pair (B.subst (Expr.up Expr.wk)) (t.subst Expr.wk) (.bvar 0))) u' :
      .sigma A B := by
    convert h2 using 1; simp only [Expr.subst]; congr 1 <;> autosubst
  have h3' : E ∣ Γ ⊢[max l l']
      .app (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
        (.lam (B.subst t.toSb)
          (.pair (B.subst (Expr.up Expr.wk)) (t.subst Expr.wk) (.bvar 0))) u' ≡
      .pair B t u' : .sigma A B := by
    convert h3 using 1 <;> (simp only [Expr.subst]; try congr 1) <;> autosubst
  exact (h1'.symm_tm' hSigΓ).trans_tm' hSigΓ (h2'.trans_tm' hSigΓ h3')

/-- First-component congruence for `Expr.pair` at fixed `B`, `u` via `idRec` transport
(no universe bump). -/
theorem cong_pair_fst (hΓ : WfCtx E Γ) (hA : E ∣ Γ ⊢[l] A)
    (hB : E ∣ (A, l) :: Γ ⊢[l'] B)
    (hBt : E ∣ Γ ⊢[l'] B.subst t.toSb) (hBt' : E ∣ Γ ⊢[l'] B.subst t'.toSb)
    (hBt_eq : E ∣ Γ ⊢[l'] B.subst t.toSb ≡ B.subst t'.toSb)
    (ht : E ∣ Γ ⊢[l] t : A) (ht' : E ∣ Γ ⊢[l] t' : A) (htt' : E ∣ Γ ⊢[l] t ≡ t' : A)
    (hu : E ∣ Γ ⊢[l'] u : B.subst t.toSb) :
    E ∣ Γ ⊢[max l l'] .pair B t u ≡ .pair B t' u : .sigma A B := by
  let ll' := max l l'
  have hmax : max l ll' = ll' := by dsimp [ll']; omega
  let Γ₁ : Ctx χ := (A, l) :: Γ
  let Id1 : Expr χ := .Id (A.subst Expr.wk) (t.subst Expr.wk) (.bvar 0)
  let Γ₂ : Ctx χ := (Id1, l) :: Γ₁
  have hΓ₁ : WfCtx E Γ₁ := hΓ.snoc hA
  have hId1 : E ∣ Γ₁ ⊢[l] Id1 := Id_bvar hΓ hA ht
  have hΓ₂ : WfCtx E Γ₂ := hΓ₁.snoc hId1
  have hwk2 : WfRen Γ₂ (Nat.succ ∘ Nat.succ) Γ := (WfRen.wk Γ₁ Id1 l).comp (WfRen.wk Γ A l)
  have hA2 : E ∣ Γ₂ ⊢[l] A.rename (Nat.succ ∘ Nat.succ) := rename_all.1 hA hΓ₂ hwk2
  have ht2 : E ∣ Γ₂ ⊢[l] t.rename (Nat.succ ∘ Nat.succ) : A.rename (Nat.succ ∘ Nat.succ) :=
    rename_all.2.2.1 ht hΓ₂ hwk2
  let B2 : Expr χ := B.rename (Expr.upr (Nat.succ ∘ Nat.succ))
  have hB2 : E ∣ (A.rename (Nat.succ ∘ Nat.succ), l) :: Γ₂ ⊢[l'] B2 :=
    rename_all.1 hB (hΓ₂.snoc hA2) (WfRen.upr hwk2)
  have hu2 : E ∣ Γ₂ ⊢[l'] u.rename (Nat.succ ∘ Nat.succ) :
      (B.subst t.toSb).rename (Nat.succ ∘ Nat.succ) := rename_all.2.2.1 hu hΓ₂ hwk2
  let Γ₃ : Ctx χ := (A.rename (Nat.succ ∘ Nat.succ), l) :: Γ₂
  have hΓ₃ : WfCtx E Γ₃ := hΓ₂.snoc hA2
  let Id2 : Expr χ := .Id ((A.rename (Nat.succ ∘ Nat.succ)).subst Expr.wk)
    ((t.rename (Nat.succ ∘ Nat.succ)).subst Expr.wk) (.bvar 0)
  have hId2 : E ∣ Γ₃ ⊢[l] Id2 := Id_bvar hΓ₂ hA2 ht2
  let Γ₄ : Ctx χ := (Id2, l) :: Γ₃
  have hΓ₄ : WfCtx E Γ₄ := hΓ₃.snoc hId2
  let M : Expr χ := B2.rename Nat.succ
  have hM : E ∣ Γ₄ ⊢[l'] M := rename_all.1 hB2 hΓ₄ (WfRen.wk Γ₃ Id2 l)
  have hv1 : E ∣ Γ₂ ⊢[l] .bvar 1 : A.rename (Nat.succ ∘ Nat.succ) := by
    convert WfTm.bvar hΓ₂ (.succ _ (.zero ..)) using 1; autosubst
  have hv0 : E ∣ Γ₂ ⊢[l] .bvar 0 :
      .Id (A.rename (Nat.succ ∘ Nat.succ)) (t.rename (Nat.succ ∘ Nat.succ)) (.bvar 1) := by
    convert WfTm.bvar hΓ₂ (.zero ..) using 1
    dsimp [Id1]; simp only [Expr.subst]; congr 1 <;> autosubst
  have hIdRec : E ∣ Γ₂ ⊢[l']
      .idRec (t.rename (Nat.succ ∘ Nat.succ)) M (u.rename (Nat.succ ∘ Nat.succ))
        (.bvar 1) (.bvar 0) : B2.subst (Expr.bvar 1).toSb := by
    have hr : E ∣ Γ₂ ⊢[l'] u.rename (Nat.succ ∘ Nat.succ) :
        M.subst (.snoc (t.rename (Nat.succ ∘ Nat.succ)).toSb
          (.refl (t.rename (Nat.succ ∘ Nat.succ)))) := by
      convert hu2 using 1; dsimp [M, B2]; autosubst
    have hrec := WfTm.idRec' hA2 ht2 hM hr hv1 hv0
    convert hrec using 1; dsimp [M, B2]; autosubst
  let Sig2 : Expr χ := .sigma (A.rename (Nat.succ ∘ Nat.succ)) B2
  have hSig2 : E ∣ Γ₂ ⊢[ll'] Sig2 := .sigma' hA2 hB2
  have hBody : E ∣ Γ₂ ⊢[ll']
      .pair B2 (.bvar 1)
        (.idRec (t.rename (Nat.succ ∘ Nat.succ)) M (u.rename (Nat.succ ∘ Nat.succ))
          (.bvar 1) (.bvar 0)) : Sig2 := .pair' hA2 hB2 hv1 hIdRec
  let σ2 : Expr χ := .lam Id1
    (.pair B2 (.bvar 1)
      (.idRec (t.rename (Nat.succ ∘ Nat.succ)) M (u.rename (Nat.succ ∘ Nat.succ))
        (.bvar 1) (.bvar 0)))
  let Pi1 : Expr χ := .pi Id1 Sig2
  have hPi1 : E ∣ Γ₁ ⊢[ll'] Pi1 := by
    simpa [ll', hmax] using WfTp.pi' hId1 hSig2
  have hF1 : E ∣ Γ₁ ⊢[ll'] σ2 : Pi1 := by
    simpa [ll', hmax] using WfTm.lam' hId1 hBody
  have hF : E ∣ Γ ⊢[ll'] .lam A σ2 : .pi A Pi1 := by
    simpa [ll', hmax] using WfTm.lam' hA hF1
  -- Specialize helper facts at context `Γ`
  let M0 : Expr χ := B.rename Nat.succ
  have hM0 : E ∣ Γ₂ ⊢[l'] M0 := rename_all.1 hB hΓ₂ (WfRen.wk Γ₁ Id1 l)
  let SigΓ : Expr χ := .sigma A B
  have hSigΓ : E ∣ Γ ⊢[ll'] SigΓ := .sigma' hA hB
  let Idtt : Expr χ := .Id A t t
  let Idtt' : Expr χ := .Id A t t'
  have hIdtt : E ∣ Γ ⊢[l] Idtt := .Id' hA ht ht
  have hIdtt' : E ∣ Γ ⊢[l] Idtt' := .Id' hA ht ht'
  have hIdEq : E ∣ Γ ⊢[l] Idtt ≡ Idtt' := .cong_Id (.refl_tp hA) (.refl_tm ht) htt'
  have hRefl : E ∣ Γ ⊢[l] .refl t : Idtt := .refl' hA ht
  have hSigΓ_wk : E ∣ (Idtt, l) :: Γ ⊢[ll']
      .sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)) :=
    .sigma' (tp_wk hΓ hIdtt hA)
      (autosubst% rename_all.1 hB ((hΓ.snoc hIdtt).snoc (tp_wk hΓ hIdtt hA))
        (autosubst% WfRen.upr (WfRen.wk Γ Idtt l)))
  have hSigΓ_wk' : E ∣ (Idtt', l) :: Γ ⊢[ll']
      .sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)) :=
    .sigma' (tp_wk hΓ hIdtt' hA)
      (autosubst% rename_all.1 hB ((hΓ.snoc hIdtt').snoc (tp_wk hΓ hIdtt' hA))
        (autosubst% WfRen.upr (WfRen.wk Γ Idtt' l)))
  let PiΓ : Expr χ := .pi Idtt (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
  let PiΓ' : Expr χ := .pi Idtt' (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
  have hPiΓ : E ∣ Γ ⊢[ll'] PiΓ := by simpa [ll', hmax] using WfTp.pi' hIdtt hSigΓ_wk
  have hPiΓ_eq : E ∣ Γ ⊢[ll'] PiΓ ≡ PiΓ' := by
    simpa [ll', hmax] using EqTp.cong_pi' hIdtt hIdtt' hIdEq (.refl_tp hSigΓ_wk)
  -- Step A: `σ2[t] ≡ σ2[t'] : PiΓ`
  have hFt_eq : E ∣ Γ ⊢[ll'] .app Pi1 (.lam A σ2) t ≡
      .app Pi1 (.lam A σ2) t' : PiΓ := by
    have hF' : E ∣ Γ ⊢[max l ll'] .lam A σ2 : .pi A Pi1 := by
      simpa [hmax] using hF
    have := EqTm.cong_app' hA (.refl_tp hPi1) (.refl_tm hF') htt'
    convert this using 1; simp only [Pi1, Id1, Sig2, B2, PiΓ, Idtt, Expr.subst]
    congr 1 <;> autosubst
  have hβt : E ∣ Γ ⊢[ll'] .app Pi1 (.lam A σ2) t ≡ σ2.subst t.toSb : PiΓ := by
    have := EqTm.app_lam' hA hPi1 hF1 ht
    convert this using 1; simp only [Pi1, Id1, Sig2, B2, PiΓ, Idtt, Expr.subst]
    congr 1 <;> autosubst
  have hβt' : E ∣ Γ ⊢[ll'] .app Pi1 (.lam A σ2) t' ≡ σ2.subst t'.toSb : PiΓ' := by
    have := EqTm.app_lam' hA hPi1 hF1 ht'
    convert this using 1; simp only [Pi1, Id1, Sig2, B2, PiΓ', Idtt', Expr.subst]
    congr 1 <;> autosubst
  have hσ2_eq : E ∣ Γ ⊢[ll'] σ2.subst t.toSb ≡ σ2.subst t'.toSb : PiΓ :=
    (hβt.symm_tm' hPiΓ).trans_tm' hPiΓ (hFt_eq.trans_tm' hPiΓ (hβt'.conv_eq hPiΓ_eq.symm_tp))
  have hσ2_app : E ∣ Γ ⊢[ll']
      .app (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
        (σ2.subst t.toSb) (.refl t) ≡
      .app (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
        (σ2.subst t'.toSb) (.refl t) : SigΓ := by
    have hσ2_eq' : E ∣ Γ ⊢[max l ll'] σ2.subst t.toSb ≡ σ2.subst t'.toSb : PiΓ := by
      simpa [hmax] using hσ2_eq
    have := EqTm.cong_app' hIdtt (.refl_tp hSigΓ_wk) hσ2_eq' (.refl_tm hRefl)
    convert this using 1; simp only [SigΓ, Expr.subst]; congr 1 <;> autosubst
  -- Step B: reduce both applications to `.pair`
  have hIdRec_body (x : Expr χ) (hx : E ∣ Γ ⊢[l] x : A)
      (hp : E ∣ Γ ⊢[l] .refl t : .Id A t x) :
      E ∣ Γ ⊢[l'] .idRec t M0 u x (.refl t) : B.subst x.toSb := by
    have hr : E ∣ Γ ⊢[l'] u : M0.subst (.snoc t.toSb (.refl t)) := by
      convert hu using 1; dsimp [M0]; autosubst
    have hrec := WfTm.idRec' hA ht hM0 hr hx hp
    convert hrec using 1; dsimp [M0]; autosubst
  have hlam_body (x : Expr χ) (hx : E ∣ Γ ⊢[l] x : A) (hIdx : E ∣ Γ ⊢[l] .Id A t x) :
      E ∣ (.Id A t x, l) :: Γ ⊢[ll']
        .pair (B.subst (Expr.up Expr.wk)) (x.subst Expr.wk)
          (.idRec (t.subst Expr.wk) (M.subst (Expr.up (Expr.up (Expr.up x.toSb))))
            (u.subst Expr.wk) (x.subst Expr.wk) (.bvar 0)) :
        .sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)) := by
    have hΓx := hΓ.snoc hIdx
    have hAx := tp_wk hΓ hIdx hA
    have htx := tm_wk hΓ hIdx ht
    have hxx := tm_wk hΓ hIdx hx
    have hBx : E ∣ (A.subst Expr.wk, l) :: (.Id A t x, l) :: Γ ⊢[l']
        B.subst (Expr.up Expr.wk) := by
      have := rename_all.1 hB (hΓx.snoc hAx) (autosubst% WfRen.upr (WfRen.wk Γ (.Id A t x) l))
      exact autosubst% this
    have hux := tm_wk hΓ hIdx hu
    have hv0x : E ∣ (.Id A t x, l) :: Γ ⊢[l] .bvar 0 :
        .Id (A.subst Expr.wk) (t.subst Expr.wk) (x.subst Expr.wk) := by
      convert WfTm.bvar hΓx (.zero ..) using 1; simp only [Expr.subst]
    have hΓxA := hΓx.snoc hAx
    have hIdx2 := Id_bvar hΓx hAx htx
    have hMx : E ∣ (.Id ((A.subst Expr.wk).subst Expr.wk) ((t.subst Expr.wk).subst Expr.wk)
          (.bvar 0), l) :: (A.subst Expr.wk, l) :: (.Id A t x, l) :: Γ ⊢[l']
        M.subst (Expr.up (Expr.up (Expr.up x.toSb))) := by
      have := rename_all.1 hBx (hΓxA.snoc hIdx2)
        (WfRen.wk ((A.subst Expr.wk, l) :: (.Id A t x, l) :: Γ) _ l)
      convert this using 1; dsimp [M, B2]; autosubst
    have hrx : E ∣ (.Id A t x, l) :: Γ ⊢[l'] u.subst Expr.wk :
        (M.subst (Expr.up (Expr.up (Expr.up x.toSb)))).subst
          (.snoc (t.subst Expr.wk).toSb (.refl (t.subst Expr.wk))) := by
      convert hux using 1; dsimp [M, B2]; autosubst
    have hrec := WfTm.idRec' hAx htx hMx hrx hxx hv0x
    have hrecx : E ∣ (.Id A t x, l) :: Γ ⊢[l']
        .idRec (t.subst Expr.wk) (M.subst (Expr.up (Expr.up (Expr.up x.toSb))))
          (u.subst Expr.wk) (x.subst Expr.wk) (.bvar 0) :
        (B.subst (Expr.up Expr.wk)).subst (x.subst Expr.wk).toSb := by
      convert hrec using 1; dsimp [M, B2]; autosubst
    exact .pair' hAx hBx hxx hrecx
  have hβ_lhs : E ∣ Γ ⊢[ll']
      .app (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
        (σ2.subst t.toSb) (.refl t) ≡
      .pair B t (.idRec t M0 u t (.refl t)) : SigΓ := by
    have := EqTm.app_lam' hIdtt hSigΓ_wk (hlam_body t ht hIdtt) hRefl
    convert this using 1 <;>
      (simp only [σ2, Id1, Idtt, B2, M, M0, SigΓ, Expr.subst]; try congr 1) <;> autosubst
  have hβ_rhs : E ∣ Γ ⊢[ll']
      .app (.sigma (A.subst Expr.wk) (B.subst (Expr.up Expr.wk)))
        (σ2.subst t'.toSb) (.refl t) ≡
      .pair B t' (.idRec t M0 u t' (.refl t)) : SigΓ := by
    have := EqTm.app_lam' hIdtt' hSigΓ_wk' (hlam_body t' ht' hIdtt') (hRefl.conv hIdEq)
    convert this using 1 <;>
      (simp only [σ2, Id1, Idtt', B2, M, M0, SigΓ, Expr.subst]; try congr 1) <;> autosubst
  -- Step C: simplify both `idRec` terms to `u`
  have hidRec_t : E ∣ Γ ⊢[l'] .idRec t M0 u t (.refl t) ≡ u : B.subst t.toSb := by
    have hr : E ∣ Γ ⊢[l'] u : M0.subst (.snoc t.toSb (.refl t)) := by
      convert hu using 1; dsimp [M0]; autosubst
    have := EqTm.idRec_refl' hA ht hM0 hr
    convert this using 1; dsimp [M0]; autosubst
  have hidRec_t' : E ∣ Γ ⊢[l'] .idRec t M0 u t' (.refl t) ≡ u : B.subst t'.toSb := by
    have hru : E ∣ Γ ⊢[l'] u ≡ u : M0.subst (.snoc t.toSb (.refl t)) := by
      convert EqTm.refl_tm hu using 1; dsimp [M0]; autosubst
    have hstep : E ∣ Γ ⊢[l']
        .idRec t M0 u t' (.refl t) ≡ .idRec t M0 u t (.refl t) :
        B.subst t'.toSb := by
      have := EqTm.cong_idRec' hA ht (.refl_tm ht) (.refl_tp hM0)
        hru (htt'.symm_tm' hA) (.refl_tm (hRefl.conv hIdEq))
      convert this using 1; dsimp [M0]; autosubst
    exact hstep.trans_tm' hBt' (hidRec_t.conv_eq hBt_eq)
  have hpair_lhs := cong_pair_snd hΓ hA hB hBt ht (hIdRec_body t ht hRefl) hu hidRec_t
  have hpair_rhs := cong_pair_snd hΓ hA hB hBt' ht'
    (hIdRec_body t' ht' (hRefl.conv hIdEq)) (hu.conv hBt_eq) hidRec_t'
  exact (hpair_lhs.symm_tm' hSigΓ).trans_tm' hSigΓ
    ((hβ_lhs.symm_tm' hSigΓ).trans_tm' hSigΓ
      (hσ2_app.trans_tm' hSigΓ (hβ_rhs.trans_tm' hSigΓ hpair_rhs)))

/-- Codomain-annotation congruence for `Expr.pair` at fixed `t`, `u` via `pair_fst_snd'`. -/
theorem cong_pair_cod (hΓ : WfCtx E Γ) (hA : E ∣ Γ ⊢[l] A)
    (hB : E ∣ (A, l) :: Γ ⊢[l'] B) (hB' : E ∣ (A, l) :: Γ ⊢[l'] B')
    (hBB' : E ∣ (A, l) :: Γ ⊢[l'] B ≡ B')
    (ht : E ∣ Γ ⊢[l] t : A) (hu : E ∣ Γ ⊢[l'] u : B.subst t.toSb)
    (hB't : E ∣ Γ ⊢[l'] B'.subst t.toSb)
    (hBB't : E ∣ Γ ⊢[l'] B.subst t.toSb ≡ B'.subst t.toSb)
    (hB'fst : E ∣ Γ ⊢[l'] B'.subst (Expr.fst A B' (.pair B t u)).toSb)
    (hB'fst_eq : E ∣ Γ ⊢[l']
      B'.subst (Expr.fst A B' (.pair B t u)).toSb ≡ B'.subst t.toSb) :
    E ∣ Γ ⊢[max l l'] .pair B t u ≡ .pair B' t u : .sigma A B := by
  let p : Expr χ := .pair B t u
  have hp : E ∣ Γ ⊢[max l l'] p : .sigma A B := .pair' hA hB ht hu
  have hSig := WfTp.sigma' hA hB
  have hSig' := WfTp.sigma' hA hB'
  have hSigEq : E ∣ Γ ⊢[max l l'] .sigma A B ≡ .sigma A B' :=
    .cong_sigma' hA hA (.refl_tp hA) hBB'
  have hp' : E ∣ Γ ⊢[max l l'] p : .sigma A B' := hp.conv hSigEq
  have hη : E ∣ Γ ⊢[max l l'] p ≡ .pair B' (.fst A B' p) (.snd A B' p) :
      .sigma A B' := .pair_fst_snd' hA hB' hp'
  have hfst : E ∣ Γ ⊢[l] .fst A B' p : A := .fst' hA hB' hp'
  have hsnd : E ∣ Γ ⊢[l'] .snd A B' p : B'.subst (Expr.fst A B' p).toSb :=
    .snd' hA hB' hp'
  have hfst_eq : E ∣ Γ ⊢[l] .fst A B' p ≡ t : A :=
    (EqTm.cong_fst' hA (.refl_tp hA) hBB'.symm_tp (.refl_tm hp')).trans_tm' hA
      (.fst_pair' hA hB ht hu)
  have hu_B't : E ∣ Γ ⊢[l'] u : B'.subst t.toSb := hu.conv hBB't
  have hu_fst : E ∣ Γ ⊢[l'] u : B'.subst (Expr.fst A B' p).toSb :=
    hu_B't.conv hB'fst_eq.symm_tp
  have hsnd_eq : E ∣ Γ ⊢[l'] .snd A B' p ≡ u : B'.subst (Expr.fst A B' p).toSb :=
    (EqTm.cong_snd' hA (.refl_tp hA) hBB'.symm_tp (.refl_tm hp')).trans_tm' hB'fst
      ((EqTm.snd_pair' hA hB ht hu).conv_eq (hBB't.trans_tp hB'fst_eq.symm_tp))
  have h1 := cong_pair_snd hΓ hA hB' hB'fst hfst hsnd hu_fst hsnd_eq
  have h2 := cong_pair_fst hΓ hA hB' hB'fst hB't hB'fst_eq hfst ht hfst_eq hu_fst
  exact (hη.trans_tm' hSig' (h1.trans_tm' hSig' h2)).conv_eq hSigEq.symm_tp

/-- Full non-circular derivation of `EqTm.cong_pair'` parameterized by the substitution facts
on `B` and `B'` (supplied by `ihB` in `subst_all` or by `WfTp.subst`/`subst_eq` in
`EqTm.cong_pair'`). -/
theorem cong_pair_aux (hΓ : WfCtx E Γ) (hA : E ∣ Γ ⊢[l] A)
    (hB : E ∣ (A, l) :: Γ ⊢[l'] B) (hB' : E ∣ (A, l) :: Γ ⊢[l'] B')
    (hBB' : E ∣ (A, l) :: Γ ⊢[l'] B ≡ B')
    (ht : E ∣ Γ ⊢[l] t : A) (ht' : E ∣ Γ ⊢[l] t' : A) (htt' : E ∣ Γ ⊢[l] t ≡ t' : A)
    (hu : E ∣ Γ ⊢[l'] u : B.subst t.toSb) (hu' : E ∣ Γ ⊢[l'] u' : B.subst t.toSb)
    (huu' : E ∣ Γ ⊢[l'] u ≡ u' : B.subst t.toSb)
    (hBt : E ∣ Γ ⊢[l'] B.subst t.toSb) (hBt' : E ∣ Γ ⊢[l'] B.subst t'.toSb)
    (hBt_eq : E ∣ Γ ⊢[l'] B.subst t.toSb ≡ B.subst t'.toSb)
    (hB't' : E ∣ Γ ⊢[l'] B'.subst t'.toSb)
    (hBB't' : E ∣ Γ ⊢[l'] B.subst t'.toSb ≡ B'.subst t'.toSb)
    (hB'fst : E ∣ Γ ⊢[l'] B'.subst (Expr.fst A B' (.pair B t' u')).toSb)
    (hB'fst_eq : E ∣ Γ ⊢[l']
      B'.subst (Expr.fst A B' (.pair B t' u')).toSb ≡ B'.subst t'.toSb) :
    E ∣ Γ ⊢[max l l'] .pair B t u ≡ .pair B' t' u' : .sigma A B := by
  have hSig := WfTp.sigma' hA hB
  have h1 := cong_pair_snd hΓ hA hB hBt ht hu hu' huu'
  have h2 := cong_pair_fst hΓ hA hB hBt hBt' hBt_eq ht ht' htt' hu'
  have h3 := cong_pair_cod hΓ hA hB hB' hBB' ht' (hu'.conv hBt_eq) hB't' hBB't' hB'fst hB'fst_eq
  exact h1.trans_tm' hSig (h2.trans_tm' hSig h3)

/-- Helper shared by `case pair'` and `case pair_fst_snd'` in `subst_all`. -/
private theorem cong_pair_of_ihB {u' : Expr χ} (σσ' : EqSb E Δ σ σ' Γ)
    (hA : E ∣ Γ ⊢[l] A)
    (hAσ : E ∣ Δ ⊢[l] A.subst σ) (hAσ' : E ∣ Δ ⊢[l] A.subst σ')
    (hAeq : E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ')
    (ihB :
      (∀ {Δ' τ}, WfSb E Δ' τ ((A, l) :: Γ) → E ∣ Δ' ⊢[l'] B.subst τ) ∧
      (∀ {Δ' τ τ'}, EqSb E Δ' τ τ' ((A, l) :: Γ) →
        E ∣ Δ' ⊢[l'] B.subst τ ≡ B.subst τ'))
    (htσ : E ∣ Δ ⊢[l] t : A.subst σ) (htσ' : E ∣ Δ ⊢[l] t' : A.subst σ')
    (hteq : E ∣ Δ ⊢[l] t ≡ t' : A.subst σ)
    (huσ : E ∣ Δ ⊢[l'] u : (B.subst (Expr.up σ)).subst t.toSb)
    (huσ'_raw : E ∣ Δ ⊢[l'] u' : (B.subst (Expr.up σ')).subst t'.toSb)
    (hueq : E ∣ Δ ⊢[l'] u ≡ u' : (B.subst (Expr.up σ)).subst t.toSb) :
    E ∣ Δ ⊢[max l l']
      .pair (B.subst (Expr.up σ)) t u ≡ .pair (B.subst (Expr.up σ')) t' u' :
      .sigma (A.subst σ) (B.subst (Expr.up σ)) := by
  have σwf := σσ'.wf_left
  have σ'wf := σσ'.wf_right
  have hBσ := ihB.1 (wfSb_up σwf hA hAσ)
  have hBσ' := ihB.1 (eqSb_up σσ' hA hAσ hAσ' hAeq).wf_right
  have hBeq := ihB.2 (eqSb_up σσ' hA hAσ hAσ' hAeq)
  have htσ'_c : E ∣ Δ ⊢[l] t' : A.subst σ := htσ'.conv hAeq.symm_tp
  have hBt : E ∣ Δ ⊢[l'] (B.subst (Expr.up σ)).subst t.toSb :=
    autosubst% ihB.1 (wfSb_snoc σwf hA hAσ htσ)
  have hBt' : E ∣ Δ ⊢[l'] (B.subst (Expr.up σ)).subst t'.toSb :=
    autosubst% ihB.1 (wfSb_snoc σwf hA hAσ htσ'_c)
  have hBt_eq : E ∣ Δ ⊢[l'] (B.subst (Expr.up σ)).subst t.toSb ≡
      (B.subst (Expr.up σ)).subst t'.toSb :=
    autosubst% ihB.2 (eqSb_snoc (EqSb.refl σwf) hA hAσ hAσ (.refl_tp hAσ) htσ htσ'_c hteq)
  have hB't' : E ∣ Δ ⊢[l'] (B.subst (Expr.up σ')).subst t'.toSb :=
    autosubst% ihB.1 (wfSb_snoc σ'wf hA hAσ' htσ')
  have hBB't' : E ∣ Δ ⊢[l'] (B.subst (Expr.up σ)).subst t'.toSb ≡
      (B.subst (Expr.up σ')).subst t'.toSb :=
    autosubst% ihB.2 (eqSb_snoc σσ' hA hAσ hAσ' hAeq htσ'_c htσ' (.refl_tm htσ'_c))
  have huσ' : E ∣ Δ ⊢[l'] u' : (B.subst (Expr.up σ)).subst t.toSb :=
    huσ'_raw.conv (hBt_eq.trans_tp hBB't').symm_tp
  have hpσ' : E ∣ Δ ⊢[max l l']
      .pair (B.subst (Expr.up σ)) t' u' :
      .sigma (A.subst σ) (B.subst (Expr.up σ)) :=
    .pair' hAσ hBσ htσ'_c (huσ'.conv hBt_eq)
  have hSigEq : E ∣ Δ ⊢[max l l']
      .sigma (A.subst σ) (B.subst (Expr.up σ)) ≡
      .sigma (A.subst σ) (B.subst (Expr.up σ')) :=
    .cong_sigma' hAσ hAσ (.refl_tp hAσ) hBeq
  have hfst : E ∣ Δ ⊢[l]
      .fst (A.subst σ) (B.subst (Expr.up σ'))
        (.pair (B.subst (Expr.up σ)) t' u') : A.subst σ :=
    .fst' hAσ hBσ' (hpσ'.conv hSigEq)
  have hfst_eq : E ∣ Δ ⊢[l]
      .fst (A.subst σ) (B.subst (Expr.up σ'))
        (.pair (B.subst (Expr.up σ)) t' u') ≡ t' : A.subst σ :=
    (EqTm.cong_fst' hAσ (.refl_tp hAσ) hBeq.symm_tp (.refl_tm (hpσ'.conv hSigEq))).trans_tm' hAσ
      (.fst_pair' hAσ hBσ htσ'_c (huσ'.conv hBt_eq))
  have hB'fst : E ∣ Δ ⊢[l'] (B.subst (Expr.up σ')).subst
      (Expr.fst (A.subst σ) (B.subst (Expr.up σ'))
        (.pair (B.subst (Expr.up σ)) t' u')).toSb :=
    autosubst% ihB.1 (wfSb_snoc σ'wf hA hAσ' (hfst.conv hAeq))
  have hB'fst_eq : E ∣ Δ ⊢[l'] (B.subst (Expr.up σ')).subst
      (Expr.fst (A.subst σ) (B.subst (Expr.up σ'))
        (.pair (B.subst (Expr.up σ)) t' u')).toSb ≡
      (B.subst (Expr.up σ')).subst t'.toSb :=
    autosubst% ihB.2 (eqSb_snoc (EqSb.refl σ'wf) hA hAσ' hAσ' (.refl_tp hAσ')
      (hfst.conv hAeq) htσ' (hfst_eq.conv_eq hAeq))
  exact cong_pair_aux σwf.wf_dom hAσ hBσ hBσ' hBeq htσ htσ'_c hteq huσ huσ' hueq
    hBt hBt' hBt_eq hB't' hBB't' hB'fst hB'fst_eq

attribute [local grind ←] WfCtx.snoc eqSb_up wfSb_up in
attribute [local grind →] EqSb.wf_left EqSb.wf_right in
attribute [local grind .] -- TODO: fwd or bwd for properties of equality?
  EqTp.refl_tp EqTp.symm_tp EqTp.trans_tp
  EqTm.refl_tm EqTm.symm_tm' EqTm.trans_tm'
  EqSb.refl in
theorem subst_all :
    (∀ {Γ l A}, E ∣ Γ ⊢[l] A →
      (∀ {Δ σ}, WfSb E Δ σ Γ → E ∣ Δ ⊢[l] A.subst σ) ∧
        ∀ {Δ σ σ'}, EqSb E Δ σ σ' Γ → E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ') ∧
    (∀ {Γ l A B}, E ∣ Γ ⊢[l] A ≡ B →
      ∀ {Δ σ σ'}, EqSb E Δ σ σ' Γ → E ∣ Δ ⊢[l] A.subst σ ≡ B.subst σ') ∧
    (∀ {Γ l A t}, E ∣ Γ ⊢[l] t : A →
      (∀ {Δ σ}, WfSb E Δ σ Γ → E ∣ Δ ⊢[l] t.subst σ : A.subst σ) ∧
        ∀ {Δ σ σ'}, EqSb E Δ σ σ' Γ → E ∣ Δ ⊢[l] t.subst σ ≡ t.subst σ' : A.subst σ) ∧
    (∀ {Γ l A t u}, E ∣ Γ ⊢[l] t ≡ u : A →
      ∀ {Δ σ σ'}, EqSb E Δ σ σ' Γ → E ∣ Δ ⊢[l] t.subst σ ≡ u.subst σ' : A.subst σ) := by
  mutual_induction WfCtx
  all_goals try dsimp
  all_goals try intros
  all_goals try simp only [Expr.subst_toSb_subst, Expr.subst_snoc_toSb_subst, Expr.subst] at *
  case ax p _ Ec _ _ ihA =>
    constructor
    . introv σ
      have := ihA.1 σ
      simp only [Expr.subst_of_isClosed _ p.2.1] at this ⊢
      apply WfTm.ax σ.wf_dom Ec this
    . introv eq
      have := ihA.1 eq.wf_left
      simp [Expr.subst_of_isClosed _ p.2.1] at this ⊢
      apply EqTm.refl_tm <| WfTm.ax eq.wf_dom Ec this
  case bvar => grind [EqSb.lookup, WfSb.lookup]
  case pi' => grind [WfTp.pi', EqTp.cong_pi']
  case sigma' => grind [WfTp.sigma', EqTp.cong_sigma']
  case Id' => grind [WfTp.Id', EqTp.cong_Id]
  case univ => grind [WfSb.wf_dom, EqSb.wf_dom, WfTp.univ]
  case el => grind [WfTp.el, EqTp.cong_el]
  case symm_tp => grind [EqSb.symm]
  case lam' => grind [WfTm.lam', EqTm.cong_lam']
  case app' ihA _ _ _ =>
    constructor
    · grind [WfTm.app']
    · introv σ
      apply EqTm.cong_app' (ihA.1 σ.wf_left) <;> grind
  case pair' hA _ _ _ ihA ihB iht ihu =>
    constructor
    · grind [WfTm.pair']
    · introv σσ'
      exact cong_pair_of_ihB σσ' hA (ihA.1 σσ'.wf_left) (ihA.1 σσ'.wf_right) (ihA.2 σσ') ihB
        (iht.1 σσ'.wf_left) (iht.1 σσ'.wf_right) (iht.2 σσ')
        (ihu.1 σσ'.wf_left) (ihu.1 σσ'.wf_right) (ihu.2 σσ')
  case fst' ihA ihB ihp =>
    constructor
    · introv σ; exact WfTm.fst' (ihA.1 σ) (ihB.1 (wfSb_up σ ‹_› (ihA.1 σ))) (ihp.1 σ)
    · introv σσ'
      exact EqTm.cong_fst' (ihA.1 σσ'.wf_left) (ihA.2 σσ')
        (ihB.2 (eqSb_up σσ' ‹_› (ihA.1 σσ'.wf_left) (ihA.1 σσ'.wf_right) (ihA.2 σσ'))) (ihp.2 σσ')
  case snd' => grind [WfTm.snd', EqTm.cong_snd']
  case refl' ihA iht =>
    constructor
    · grind [WfTm.refl']
    · introv σσ'
      exact cong_refl_aux σσ'.wf_dom (ihA.1 σσ'.wf_left)
        (iht.1 σσ'.wf_left) ((iht.1 σσ'.wf_right).conv (ihA.2 σσ').symm_tp) (iht.2 σσ')
  case idRec' A t _ _ _ _ ihA iht ihC _ _ _ =>
    constructor
    · introv σ
      have Γ := σ.wf_cod
      have Δ := σ.wf_dom
      have Aσ := ihA.1 σ
      apply WfTm.idRec' Aσ _ ?C
      case C =>
        apply ihC.1
        convert wfSb_up (wfSb_up σ A Aσ) (Id_bvar Γ A t) _ using 1
        · autosubst
        · exact autosubst% Id_bvar Δ Aσ (iht.1 σ)
      all_goals grind
    · introv σσ'
      have σ := σσ'.wf_left
      have σ' := σσ'.wf_right
      have Γ := σ.wf_cod
      have Δ := σ.wf_dom
      have Aσ := ihA.1 σ
      have Aσ' := ihA.1 σ'
      apply EqTm.cong_idRec' Aσ _ _ ?C
      case C =>
        apply ihC.2
        convert eqSb_up (eqSb_up σσ' A Aσ Aσ' (ihA.2 σσ')) (Id_bvar Γ A t) _ _ _ using 1
        · autosubst
        · exact autosubst% Id_bvar Δ Aσ (iht.1 σ)
        · exact autosubst% WfTp.Id' (tp_wk Δ Aσ Aσ') (tm_wk Δ Aσ (iht.1 σ'))
            (.conv (.bvar (Δ.snoc Aσ) (.zero ..)) (eqTp_wk Δ Aσ (ihA.2 σσ')))
        · have := (eqSb_up σσ' A Aσ Aσ' (ihA.2 σσ')).lookup (.zero ..)
          exact autosubst% EqTp.cong_Id
            (eqTp_wk Δ Aσ (ihA.2 σσ'))
            (eqTm_wk Δ Aσ (iht.2 σσ'))
            (autosubst% this)
      all_goals grind
  case code => grind [WfTm.code, EqTm.cong_code]
  case conv => grind [WfTm.conv, EqTm.conv_eq]
  case cong_idRec' A t _ _ _ _ _ ihA iht ihtt' ihC _ _ _ _ _ σσ' _ =>
    -- Note: copy-pasted from above.
    have σ := σσ'.wf_left
    have σ' := σσ'.wf_right
    have Γ := σ.wf_cod
    have Δ := σ.wf_dom
    have Aσ := ihA.1 σ
    have Aσ' := ihA.1 σ'
    apply EqTm.cong_idRec' Aσ _ _ ?C
    case C =>
      apply ihC
      convert eqSb_up (eqSb_up σσ' A Aσ Aσ' (ihA.2 σσ')) (Id_bvar Γ A t) _ _ _ using 1
      · autosubst
      · exact autosubst% Id_bvar Δ Aσ (iht.1 σ)
      · exact autosubst% WfTp.Id' (tp_wk Δ Aσ Aσ') (tm_wk Δ Aσ (iht.1 σ'))
          (.conv (.bvar (Δ.snoc Aσ) (.zero ..)) (eqTp_wk Δ Aσ (ihA.2 σσ')))
      · have := (eqSb_up σσ' A Aσ Aσ' (ihA.2 σσ')).lookup (.zero ..)
        exact autosubst% EqTp.cong_Id
          (eqTp_wk Δ Aσ (ihA.2 σσ'))
          (eqTm_wk Δ Aσ (iht.2 σσ'))
          (autosubst% this)
    all_goals grind
  case cong_fst' =>
    rename_i ihA ihAA' ihBB' ihpp' _ _ _ σσ'
    exact EqTm.cong_fst' (ihA.1 σσ'.wf_left) (ihAA' σσ')
      (ihBB' (eqSb_up σσ' ‹_› (ihA.1 σσ'.wf_left) (ihA.1 σσ'.wf_right) (ihA.2 σσ'))) (ihpp' σσ')
  case app_lam' =>
    rename_i ihA ihB iht ihu _ _ _ σσ'
    have Aσ' := ihA.1 σσ'.wf_right
    have Bσ' := ihB.1 (wfSb_up σσ'.wf_right ‹_› Aσ')
    have tσ' := iht.1 (wfSb_up σσ'.wf_right ‹_› Aσ')
    have uσ' := ihu.1 σσ'.wf_right
    have lhs := EqTm.cong_app' (ihA.1 σσ'.wf_left)
      (ihB.2 (eqSb_up σσ' ‹_› (ihA.1 σσ'.wf_left) Aσ' (ihA.2 σσ')))
      (EqTm.cong_lam' (ihA.1 σσ'.wf_left) Aσ' (ihA.2 σσ')
        (iht.2 (eqSb_up σσ' ‹_› (ihA.1 σσ'.wf_left) Aσ' (ihA.2 σσ'))))
      (ihu.2 σσ')
    have rhs := EqTm.app_lam' Aσ' Bσ' tσ' uσ'
    have hBeq := ihB.2 (eqSb_snoc σσ' ‹_› (ihA.1 σσ'.wf_left) Aσ' (ihA.2 σσ')
      (ihu.1 σσ'.wf_left) uσ' (ihu.2 σσ'))
    have hBt := ihB.1 (wfSb_snoc σσ'.wf_left ‹_› (ihA.1 σσ'.wf_left) (ihu.1 σσ'.wf_left))
    exact lhs.trans_tm' (autosubst% hBt) (autosubst% rhs.conv_eq (autosubst% hBeq.symm_tp))
  case fst_pair' =>
    rename_i ihA ihB iht _ _ _ σσ' ihu
    have Aσ := ihA.1 σσ'.wf_left
    have Bσ := ihB.1 (wfSb_up σσ'.wf_left ‹_› Aσ)
    have tσ := iht.1 σσ'.wf_left
    have teq := iht.2 σσ'
    have uσ := ihu.1 σσ'.wf_left
    exact (EqTm.fst_pair' Aσ Bσ tσ (autosubst% uσ)).trans_tm' Aσ teq
  case snd_pair' =>
    rename_i ihA ihB iht _ _ _ σσ' ihu
    have Aσ := ihA.1 σσ'.wf_left
    have Bσ := ihB.1 (wfSb_up σσ'.wf_left ‹_› Aσ)
    have tσ := iht.1 σσ'.wf_left
    have uσ := ihu.1 σσ'.wf_left
    have ueq := ihu.2 σσ'
    have hBt := ihB.1 (wfSb_snoc σσ'.wf_left ‹_› Aσ tσ)
    have h1 := EqTm.snd_pair' Aσ Bσ tσ (autosubst% uσ)
    exact h1.trans_tm' (autosubst% hBt) (autosubst% ueq)
  case idRec_refl' A t _ _ ihA iht ihC _ _ _ σσ' _ =>
    have σ := σσ'.wf_left
    have σ' := σσ'.wf_right
    have Γ := σ.wf_cod
    have Δ := σ.wf_dom
    have Aσ := ihA.1 σ
    have Aσ' := ihA.1 σ'
    have Id := Id_bvar Γ A t
    apply (EqTm.idRec_refl' Aσ _ ?C ..).trans_tm' ?C'
    case C =>
      apply ihC.1
      convert wfSb_up (wfSb_up σ A Aσ) Id _ using 1
      · autosubst
      · exact autosubst% Id_bvar Δ Aσ (iht.1 σ)
    case C' =>
      autosubst; apply ihC.1
      have := wfSb_snoc σ A Aσ (iht.1 σ)
      apply wfSb_snoc this Id
      · exact autosubst% WfTp.Id' Aσ (iht.1 σ) (iht.1 σ)
      · exact autosubst% WfTm.refl' Aσ (iht.1 σ)
    all_goals grind
  case code_el iha _ _ _ eq =>
    have aσ' := iha.1 eq.wf_right
    have := aσ'.le_univMax
    apply (iha.2 eq).trans_tm' (WfTp.univ eq.wf_dom <| by omega)
    apply EqTm.code_el aσ'
  case lam_app' ihA ihB ihf _ _ _ σσ' =>
    apply (ihf.2 σσ').trans_tm' (by grind [WfTp.pi'])
    have := EqTm.lam_app'
      (ihA.1 <| σσ'.wf_right)
      (ihB.1 <| by grind)
      (ihf.1 <| σσ'.wf_right)
    convert this.conv_eq _ using 3 <;> autosubst
    grind [EqTp.cong_pi', EqSb.symm, Expr.up_eq_snoc]
  case pair_fst_snd' hA _ _ ihA ihB ihp _ _ _ σσ' =>
    have Aσ := ihA.1 σσ'.wf_left
    have Aσ' := ihA.1 σσ'.wf_right
    have Aeq := ihA.2 σσ'
    have Bσ := ihB.1 (wfSb_up σσ'.wf_left hA Aσ)
    have Bσ' := ihB.1 (wfSb_up σσ'.wf_right hA Aσ')
    have Beq := ihB.2 (eqSb_up σσ' hA Aσ Aσ' Aeq)
    have pσ := ihp.1 σσ'.wf_left
    have pσ' := ihp.1 σσ'.wf_right
    have peq := ihp.2 σσ'
    exact (EqTm.pair_fst_snd' Aσ Bσ pσ).trans_tm' (.sigma' Aσ Bσ)
      (cong_pair_of_ihB σσ' hA Aσ Aσ' Aeq ihB
        (.fst' Aσ Bσ pσ) (.fst' Aσ' Bσ' pσ') (.cong_fst' Aσ Aeq Beq peq)
        (.snd' Aσ Bσ pσ) (.snd' Aσ' Bσ' pσ') (.cong_snd' Aσ Aeq Beq peq))
  case symm_tm' => grind [EqTm.conv_eq, EqSb.symm]
  grind_cases

end SubstProof

/-! ## Substitution helper lemmas -/

open SubstProof

theorem WfTp.subst_eq (h : E ∣ Γ ⊢[l] A) (hσσ' : EqSb E Δ σ σ' Γ) :
    E ∣ Δ ⊢[l] A.subst σ ≡ A.subst σ' :=
  subst_all.1 h |>.2 hσσ'

theorem EqTp.subst_eq (h : E ∣ Γ ⊢[l] A ≡ B) (hσσ' : EqSb E Δ σ σ' Γ) :
    E ∣ Δ ⊢[l] A.subst σ ≡ B.subst σ' :=
  subst_all.2.1 h hσσ'

theorem WfTm.subst_eq (h : E ∣ Γ ⊢[l] t : A) (hσσ' : EqSb E Δ σ σ' Γ) :
    E ∣ Δ ⊢[l] t.subst σ ≡ t.subst σ' : A.subst σ :=
  subst_all.2.2.1 h |>.2 hσσ'

theorem EqTm.subst_eq (h : E ∣ Γ ⊢[l] t ≡ u : A) (hσσ' : EqSb E Δ σ σ' Γ) :
    E ∣ Δ ⊢[l] t.subst σ ≡ u.subst σ' : A.subst σ :=
  subst_all.2.2.2 h hσσ'

theorem WfTp.subst (h : E ∣ Γ ⊢[l] A) (hσ : WfSb E Δ σ Γ) : E ∣ Δ ⊢[l] A.subst σ :=
  subst_all.1 h |>.1 hσ

theorem EqTp.subst (h : E ∣ Γ ⊢[l] A ≡ B) (hσ : WfSb E Δ σ Γ) :
    E ∣ Δ ⊢[l] A.subst σ ≡ B.subst σ :=
  h.subst_eq (EqSb.refl hσ)

theorem WfTm.subst (h : E ∣ Γ ⊢[l] t : A) (hσ : WfSb E Δ σ Γ) :
    E ∣ Δ ⊢[l] t.subst σ : A.subst σ :=
  subst_all.2.2.1 h |>.1 hσ

theorem EqTm.subst (h : E ∣ Γ ⊢[l] t ≡ u : A) (hσ : WfSb E Δ σ Γ) :
    E ∣ Δ ⊢[l] t.subst σ ≡ u.subst σ : A.subst σ :=
  h.subst_eq (EqSb.refl hσ)

/-! ## Consequences of substitution -/

namespace WfSb

theorem snoc : WfSb E Δ σ Γ → E ∣ Γ ⊢[l] A → E ∣ Δ ⊢[l] t : A.subst σ →
    WfSb E Δ (Expr.snoc σ t) ((A,l) :: Γ) :=
  fun σ A t => wfSb_snoc σ A (A.subst σ) t

theorem up : WfSb E Δ σ Γ → E ∣ Γ ⊢[l] A →
    WfSb E ((A.subst σ, l) :: Δ) (Expr.up σ) ((A, l) :: Γ) :=
  fun σ A => wfSb_up σ A (A.subst σ)

end WfSb

namespace EqSb

theorem up : EqSb E Δ σ σ' Γ → E ∣ Γ ⊢[l] A →
    EqSb E ((A.subst σ, l) :: Δ) (Expr.up σ) (Expr.up σ') ((A, l) :: Γ) :=
  fun σσ' A => eqSb_up σσ' A (A.subst σσ'.wf_left) (A.subst σσ'.wf_right) (A.subst_eq σσ')

end EqSb

/-- The type of any axiom is closed,
so can be used in any context without weakening. -/
theorem Axioms.Wf.atCtx {c Al} : E.Wf → WfCtx E Γ → E c = some Al → E ∣ Γ ⊢[Al.val.2] Al.val.1 := by
  intro E Γwf Ec
  induction Γ
  . exact E Ec
  . rename_i ih
    rcases Γwf with _ | ⟨Γwf, A⟩
    simpa [Expr.subst_of_isClosed _ Al.2.1] using (ih Γwf).subst (SubstProof.wfSb_wk Γwf A)

end SynthLean
