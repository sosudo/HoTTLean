import HoTTLean.Syntax.Inversion
import HoTTLean.Syntax.Synth
import HoTTLean.Model.Unstructured.UHom
import HoTTLean.Tactic.Part

import HoTTLean.ForMathlib

local macro "simp_part" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [
    Part.mem_assert_iff, Part.mem_bind_iff, Part.mem_map_iff,
    Part.pure_eq_some, Part.bind_eq_bind, Part.map_bind,
    Part.map_some, Part.mem_some_iff,
    exists_true_left, exists_const] $(loc)?)

universe v u

open CategoryTheory Limits

noncomputable section

namespace Model.UnstructuredUniverse

open SynthLean

variable {𝒞 : Type u} [Category.{v} 𝒞]
variable [ChosenTerminal 𝒞]

open ChosenTerminal

/-! ## Universe level bound helpers -/

section univBounds
variable {s : UHomSeq 𝒞} {χ : Type*} {E : Axioms χ} (slen : E.uMax ≤ s.length)
variable {Γ : Ctx χ} {A B t u : Expr χ} {l : Nat}
include slen

theorem _root_.SynthLean.EqTp.lt_slen (H : E ∣ Γ ⊢[l] A ≡ B) : l < s.length + 1 := by
  have := H.le_univMax
  omega

theorem _root_.SynthLean.WfTp.lt_slen (H : E ∣ Γ ⊢[l] A) : l < s.length + 1 :=
  (EqTp.refl_tp H).lt_slen slen

theorem _root_.SynthLean.EqTm.lt_slen (H : E ∣ Γ ⊢[l] t ≡ u : A) : l < s.length + 1 :=
  H.wf_tp.lt_slen slen

theorem _root_.SynthLean.WfTm.lt_slen (H : E ∣ Γ ⊢[l] t : A) : l < s.length + 1 :=
  H.wf_tp.lt_slen slen

end univBounds

namespace UHomSeq

/-! ## Extension sequences -/

/-- `s.ExtSeq Γ Γ'` is a diff from the semantic context `Γ` to `Γ'`,
where `Γ` is a prefix of `Γ'`.
It witnesses a sequence of context extension operations in `s`
that built `Γ'` on top of `Γ`.
We write `Γ ≤ Γ'`. -/
inductive ExtSeq (s : UHomSeq 𝒞) (Γ : 𝒞) : 𝒞 → Type (max u v) where
  | nil : s.ExtSeq Γ Γ
  | snoc {Γ'} {l : Nat} (d : s.ExtSeq Γ Γ') (llen : l < s.length + 1) (A : Γ' ⟶ s[l].Ty) :
    s.ExtSeq Γ (s[l].ext A)

namespace ExtSeq
variable {s : UHomSeq 𝒞}

-- Q : What would a `Lookup` `Prop` family for `ExtSeq` look like?
-- The purpose of adding it would be to totalize `var`, `tp`, and other functions.

@[simp]
def length {Γ Γ' : 𝒞} : s.ExtSeq Γ Γ' → ℕ
  | nil => 0
  | snoc d _ _ => d.length + 1

/-- The list of universe levels of the types extended by `d`, innermost first. -/
@[simp]
def lvls {Γ Γ' : 𝒞} : s.ExtSeq Γ Γ' → List Nat
  | nil => []
  | snoc (l := l) d _ _ => l :: d.lvls

@[simp]
def append {Γ₁ Γ₂ Γ₃ : 𝒞} : s.ExtSeq Γ₁ Γ₂ → s.ExtSeq Γ₂ Γ₃ → s.ExtSeq Γ₁ Γ₃
  | d, .nil           => d
  | d, .snoc e llen A => .snoc (d.append e) llen A

theorem append_assoc {Γ₁ Γ₂ Γ₃ Γ₄ : 𝒞}
    (d₁ : s.ExtSeq Γ₁ Γ₂) (d₂ : s.ExtSeq Γ₂ Γ₃) (d₃ : s.ExtSeq Γ₃ Γ₄) :
    d₁.append (d₂.append d₃) = (d₁.append d₂).append d₃ := by
  induction d₃ <;> simp [*]

/-- The composite display map associated to a sequence. -/
@[simp]
def disp {Γ Γ' : 𝒞} : s.ExtSeq Γ Γ' → (Γ' ⟶ Γ)
  | .nil => 𝟙 _
  | snoc (l := l) d _ A =>
    s[l].disp A ≫ d.disp

/-- Weaken a substitution and its domain by an extension sequence.
```
Δ ⊢ σ : Γ  d : Γ ≤ Γ'
-----------------------------
Δ ≤ Δ.d[σ]  Δ.d[σ] ⊢ σ.d : Γ'
```
where
```
Δ ⊢ σ : Γ  d : Γ ≤ Γ.Aₙ.….A₁
-----------------------------
Δ.d[σ] ≡ Δ.Aₙ[σ].….A₁[⋯]
```
-/
@[simp]
def substWk {Δ Γ Γ' : 𝒞} (σ : Δ ⟶ Γ) : s.ExtSeq Γ Γ' → Σ (Δ' : 𝒞), s.ExtSeq Δ Δ' × (Δ' ⟶ Γ')
  | .nil => ⟨Δ, .nil, σ⟩
  | snoc (l := l) d llen A =>
    let ⟨Δ, d, σ⟩ := d.substWk σ
    ⟨s[l].ext (σ ≫ A), d.snoc llen (σ ≫ A), s[l].substWk σ A⟩

@[simp]
theorem substWk_length {Δ Γ Γ' : 𝒞} (σ : Δ ⟶ Γ) (d : s.ExtSeq Γ Γ') :
    (d.substWk σ).2.1.length = d.length := by
  induction d <;> simp [substWk, *]

@[functor_map (attr := reassoc)]
theorem substWk_disp {Δ Γ Γ' : 𝒞} (σ : Δ ⟶ Γ) (d : s.ExtSeq Γ Γ') :
    (d.substWk σ).2.2 ≫ d.disp = (d.substWk σ).2.1.disp ≫ σ := by
  induction d generalizing σ <;> simp [substWk, substWk_disp_assoc, *]

/-- `Γ.Aₖ.….A₀ ⊢ vₙ : Aₙ[↑ⁿ⁺¹]` -/
protected def var {Γ Γ' : 𝒞} {l : Nat} (llen : l < s.length + 1) :
    s.ExtSeq Γ Γ' → ℕ → Part (Γ' ⟶ s[l].Tm)
  | .nil, _ => .none
  | snoc (l := l') _ _ A, 0 =>
    Part.assert (l' = l) fun l'l =>
    return l'l ▸ s[l'].var A
  | snoc (l := l') d _ A, n+1 => do
    let v ← d.var llen n
    return (s[l'].disp A) ≫ v

/-- `Γ.Aₖ.….A₀ ⊢ Aₙ[↑ⁿ⁺¹]` -/
protected def tp {Γ Γ' : 𝒞} {l : Nat} (llen : l < s.length + 1) :
    s.ExtSeq Γ Γ' → ℕ → Part (Γ' ⟶ s[l].Ty)
  | .nil, _ => .none
  | snoc (l := l') _ _ A, 0 =>
    Part.assert (l' = l) fun l'l =>
    return l'l ▸ (s[l'].disp A) ≫ A
  | snoc (l := l') d _ A, n+1 => do
    let v ← d.tp llen n
    return (s[l'].disp A) ≫ v

theorem var_tp {Γ Γ' : 𝒞} {l : Nat} (d : s.ExtSeq Γ Γ') (llen : l < s.length + 1) (n : ℕ) :
    (d.var llen n).map (· ≫ s[l].tp) = d.tp llen n := by
  induction d generalizing n
  · simp [ExtSeq.var, ExtSeq.tp]
  next l' _ _ _ ih =>
    cases n
    · dsimp [ExtSeq.var, ExtSeq.tp]
      by_cases eq : l' = l
      · cases eq
        simp [Part.assert_pos rfl]
      · simp [Part.assert_neg eq]
    · simp [ExtSeq.var, ExtSeq.tp, ← ih]

theorem var_eq_of_lt_length {l i} {llen : l < s.length + 1} {sΓ sΓ' sΓ'' : 𝒞}
    (d : s.ExtSeq sΓ sΓ') (e : s.ExtSeq sΓ' sΓ'') :
    i < e.length → (d.append e).var llen i = e.var llen i := by
  induction e generalizing i with
  | nil => simp
  | snoc _ _ _ ih =>
    intro h
    cases i
    · simp [ExtSeq.var]
    · simp only [length, Nat.add_lt_add_iff_right] at h
      simp [ExtSeq.var, ih h]

theorem var_append_add_length {l i} {llen : l < s.length + 1} {sΓ sΓ' sΓ'' : 𝒞}
    (d : s.ExtSeq sΓ sΓ') (e : s.ExtSeq sΓ' sΓ'') :
    (d.append e).var llen (i + e.length) = (d.var llen i).map (e.disp ≫ ·) := by
  induction e <;> (simp [ExtSeq.var, Part.bind_some_eq_map, Part.map_map, *]; rfl)

theorem var_substWk_add_length {l i} {llen : l < s.length + 1} {sΔ sΔ' sΓ sΓ' : 𝒞}
    (d : s.ExtSeq sΔ sΔ') (σ : sΔ' ⟶ sΓ) (e : s.ExtSeq sΓ sΓ') :
    let ⟨_, d', _⟩ := e.substWk σ
    (d.append d').var llen (i + e.length) = (d.var llen i).map (d'.disp ≫ ·) := by
  rw [← e.substWk_length σ]
  apply var_append_add_length

theorem var_substWk_of_lt_length {l i} {Δ Γ Γ' : 𝒞} (σ : Δ ⟶ Γ) (d : s.ExtSeq Γ Γ')
    (llen : l < s.length + 1) {st} (st_mem : st ∈ d.var llen i) :
    i < d.length → ((substWk σ d).2.2) ≫ st ∈ (substWk σ d).2.1.var llen i := by
  induction d generalizing i with
  | nil => simp
  | snoc _ _ _ ih =>
    intro h
    cases i
    · clear ih
      dsimp [ExtSeq.var] at st_mem ⊢
      rw [Part.mem_assert_iff] at st_mem
      obtain ⟨rfl, st_mem⟩ := st_mem
      rw [Part.mem_some_iff] at st_mem
      subst st_mem
      rw [Part.assert_pos rfl]
      simp only [UnstructuredUniverse.substWk_var]
      exact ⟨trivial, rfl⟩
    · simp only [length, Nat.add_lt_add_iff_right] at h
      dsimp [ExtSeq.var] at st_mem ⊢
      rw [Part.mem_bind_iff] at st_mem
      obtain ⟨a, amem, ha⟩ := st_mem
      rw [Part.mem_some_iff] at ha
      subst ha
      exact Part.mem_bind (ih amem h) <| by
        rw [Part.mem_some_iff]
        simp only [← Category.assoc, UnstructuredUniverse.substWk_disp]

end ExtSeq

/-! ## Contextual objects -/

-- Q: Should we get rid of `CObj` altogether, and generalize interpretation to `ExtSeq`s?
/-- A "contextual" object (as in Cartmell's contextual categories),
i.e., one of the form `1.Aₙ₋₁.….A₀`,
together with the extension sequence `[Aₙ₋₁ :: … :: A₀]`.

This kind of object can be destructured. -/
abbrev CObj (s : UHomSeq 𝒞) : Type (max u v) := Σ Γ : 𝒞, s.ExtSeq (𝟭_ 𝒞) Γ

abbrev nilCObj (s : UHomSeq 𝒞) : s.CObj :=
  ⟨𝟭_ 𝒞, .nil⟩

namespace CObj
variable {s : UHomSeq 𝒞}

abbrev snoc {l : Nat} (Γ : s.CObj) (llen : l < s.length + 1) (A : Γ.1 ⟶ s[l].Ty) : s.CObj :=
  ⟨s[l].ext A, Γ.2.snoc llen A⟩

@[simps]
def append {sΓ' : 𝒞} (Γ : s.CObj) (d : s.ExtSeq Γ.1 sΓ') : s.CObj :=
  ⟨sΓ', Γ.2.append d⟩

@[simp]
theorem append_nil (Γ : s.CObj) : Γ.append .nil = Γ := rfl

@[simp]
theorem append_snoc {sΓ' : 𝒞} {l} (Γ : s.CObj) (d : s.ExtSeq Γ.1 sΓ')
    (llen : l < s.length + 1) (A : sΓ' ⟶ s[l].Ty) :
    Γ.append (d.snoc llen A) = (Γ.append d).snoc llen A := rfl

def substWk {sΓ sΓ' : 𝒞} (Δ : s.CObj) (σ : Δ.1 ⟶ sΓ) (d : s.ExtSeq sΓ sΓ') :
    Σ (Δ' : s.CObj), Δ'.1 ⟶ sΓ' :=
  let ⟨Δ', d', σ'⟩ := d.substWk σ
  ⟨⟨Δ', Δ.2.append d'⟩, σ'⟩

@[simp]
theorem substWk_nil {sΓ : 𝒞} (Δ : s.CObj) (σ : Δ.1 ⟶ sΓ) :
    Δ.substWk σ .nil = ⟨Δ, σ⟩ := rfl

theorem substWk_snoc {sΓ sΓ' : 𝒞} {l} (Δ : s.CObj) (σ : Δ.1 ⟶ sΓ) (d : s.ExtSeq sΓ sΓ')
    (llen : l < s.length + 1) (A : sΓ' ⟶ s[l].Ty) :
    Δ.substWk σ (d.snoc llen A) =
      let ⟨Δ', σ'⟩ := Δ.substWk σ d
     ⟨Δ'.snoc llen (σ' ≫ A), s[l].substWk σ' A⟩ := rfl

protected def var {l : Nat} (Γ : s.CObj) (llen : l < s.length + 1) (i : ℕ) :
    Part (Γ.1 ⟶ s[l].Tm) :=
  Γ.2.var llen i

protected def tp {l : Nat} (Γ : s.CObj) (llen : l < s.length + 1) (i : ℕ) :
    Part (Γ.1 ⟶ s[l].Ty) :=
  Γ.2.tp llen i

@[simp]
theorem mem_var_zero {Γ : s.CObj} {l' l'len A l} {llen : l < s.length + 1} {x} :
    x ∈ (Γ.snoc (l := l') l'len A).var llen 0 ↔
    ∃ l'l : l' = l, x = l'l ▸ s[l'].var A := by
  dsimp only [UHomSeq.CObj.var, UHomSeq.CObj.snoc, UHomSeq.ExtSeq.var]
  simp only [Part.mem_assert_iff, Part.pure_eq_some, Part.mem_some_iff]
  exact exists_congr fun h => by subst h; rfl

@[simp]
theorem mem_var_succ {Γ : s.CObj} {l' l'len A l i} {llen : l < s.length + 1} {x} :
    x ∈ (Γ.snoc (l := l') l'len A).var llen (i+1) ↔
    ∃ a ∈ Γ.var llen i, x = (s[l'].disp A) ≫ a := by
  dsimp only [UHomSeq.CObj.var, UHomSeq.CObj.snoc, UHomSeq.ExtSeq.var]
  rw [Part.bind_eq_bind, Part.mem_bind_iff]
  simp only [Part.pure_eq_some, Part.mem_some_iff]

theorem var_tp {l : Nat} (Γ : s.CObj) (llen : l < s.length + 1) (i : ℕ) :
    (Γ.var llen i).map (· ≫ s[l].tp) = Γ.tp llen i :=
  Γ.2.var_tp llen i

/-- The list of universe levels of the types in `Γ`, innermost first. -/
def lvls (Γ : s.CObj) : List Nat := Γ.2.lvls

@[simp]
theorem lvls_snoc {l} (Γ : s.CObj) (llen : l < s.length + 1) (A : Γ.1 ⟶ s[l].Ty) :
    (Γ.snoc llen A).lvls = l :: Γ.lvls := rfl

@[simp]
theorem lvls_nil : (s.nilCObj).lvls = [] := rfl

theorem var_lvls {l : Nat} (Γ : s.CObj) (llen : l < s.length + 1) (i : ℕ) {x} :
    x ∈ Γ.var llen i → Γ.lvls[i]?.getD default = l := by
  rcases Γ with ⟨_, ext⟩
  induction ext generalizing i with
  | nil => intro h; cases Part.notMem_none _ h
  | snoc d l'len A ih =>
    intro h
    cases i
    · obtain ⟨rfl, _⟩ := (CObj.mem_var_zero (Γ := ⟨_, d⟩)).1 h; rfl
    · obtain ⟨_, ha, _⟩ := (CObj.mem_var_succ (Γ := ⟨_, d⟩)).1 h; exact ih _ ha

end CObj
end UHomSeq

/-! ## Interpretation -/

/-- An interpretation of a signature consists of a semantic term for each named axiom.
This is the semantic equivalent of `Axioms χ`. -/
structure Interpretation (χ : Type*) (s : UHomSeq 𝒞) where
  ax (c : χ) (l : Nat) (_ : l < s.length + 1 := by get_elem_tactic) :
    Option ((𝟭_ 𝒞) ⟶ s[l].Tm)
  -- We cannot state well-formedness yet: that needs `ofType`.

namespace Interpretation

variable {s : UHomSeq 𝒞} {χ : Type*} (I : Interpretation χ s)
variable [s.PiSeq] [s.SigSeq] [s.IdSeq]
open UHomSeq PiSeq SigSeq IdSeq

mutual
/- Recall: cannot have `ofCtx` appearing in the output types
(that would be induction-recursion or something like it),
thus the context must be an *input*. -/
def ofType (Γ : s.CObj) (l : Nat) :
    Expr χ → (_ : l < s.length + 1 := by get_elem_tactic) → Part (Γ.1 ⟶ s[l].Ty)
  | .pi A B, _ =>
    let i := synthLvl.go Γ.lvls A
    let j := synthLvl.go (i :: Γ.lvls) B
    Part.assert (l = max i j) fun lij => do
    have ilen : i < s.length + 1 := by omega
    have jlen : j < s.length + 1 := by omega
    let A ← ofType Γ i A
    let B ← ofType (Γ.snoc ilen A) j B
    return lij ▸ (s.polyPi i j ilen jlen).Pi B
  | .sigma A B, _ =>
    let i := synthLvl.go Γ.lvls A
    let j := synthLvl.go (i :: Γ.lvls) B
    Part.assert (l = max i j) fun lij => do
    have ilen : i < s.length + 1 := by omega
    have jlen : j < s.length + 1 := by omega
    let A ← ofType Γ i A
    let B ← ofType (Γ.snoc ilen A) j B
    return lij ▸ (s.polySig i j ilen jlen).Sig B
  | .Id A a0 a1, llen => do
    let A ← ofType Γ l A
    let a0 ← ofTerm Γ l a0
    let a1 ← ofTerm Γ l a1
    Part.assert (a0 ≫ s[l].tp = A) fun eq0 => do
    Part.assert (a1 ≫ s[l].tp = A) fun eq1 => do
    return (s.idIntro l llen).Id a0 a1 eq0 eq1
  | .univ i, _ =>
    Part.assert (l = i + 1) fun li => do
    return li ▸ (s.homSucc i).wkU Γ.1
  | .el t, _ => do
    Part.assert (l < s.length) fun llen => do
    let A ← ofTerm Γ (l+1) t
    Part.assert (A ≫ s[l+1].tp = (s.homSucc l).wkU Γ.1) fun A_tp => do
    return s.el llen A A_tp
  | _, _ => .none

def ofTerm (Γ : s.CObj) (l : Nat) :
    Expr χ → (_ : l < s.length + 1 := by get_elem_tactic) → Part (Γ.1 ⟶ s[l].Tm)
  | .ax c A, llen =>
    Part.assert (A.isClosed = true ∧ l = synthLvl.go [] A) fun _ => do
    let some sc := I.ax c l | Part.assert False nofun
    return isTerminal.from Γ.1 ≫ sc
  | .bvar i, llen => Γ.var llen i
  | .lam A e, _ =>
    let i := synthLvl.go Γ.lvls A
    let j := synthLvl.go (i :: Γ.lvls) e
    Part.assert (l = max i j) fun lij => do
    have ilen : i < s.length + 1 := by omega
    have jlen : j < s.length + 1 := by omega
    let A ← ofType Γ i A
    let e ← ofTerm (Γ.snoc ilen A) j e
    return lij ▸ (s.polyPi i j ilen jlen).lam (A := A) (e ≫ s[j].tp) e rfl
  | .app B f a, llen =>
    let i := synthLvl.go Γ.lvls a
    Part.assert (i < s.length + 1) fun ilen => do
    let f ← ofTerm Γ (max i l) f
    let a ← ofTerm Γ i a
    let B ← ofType (Γ.snoc ilen (a ≫ s[i].tp)) l B
    Part.assert (f ≫ s[max i l].tp = (s.polyPi i l ilen llen).Pi B) fun h =>
    return (s.polyPi i l ilen llen).app B f h a rfl
  | .pair B t u, _ =>
    let i := synthLvl.go Γ.lvls t
    let j := synthLvl.go Γ.lvls u
    Part.assert (l = max i j) fun lij => do
    have ilen : i < s.length + 1 := by omega
    have jlen : j < s.length + 1 := by omega
    let t ← ofTerm Γ i t
    let B ← ofType (Γ.snoc ilen (t ≫ s[i].tp)) j B
    let u ← ofTerm Γ j u
    Part.assert (u ≫ s[j].tp = (s[i].sec _ t rfl) ≫ B) fun u_tp =>
    return lij ▸ (s.polySig i j ilen jlen).pair B t rfl u u_tp
  | .fst A B p, llen =>
    let j := synthLvl.go (l :: Γ.lvls) B
    Part.assert (j < s.length + 1) fun jlen => do
    -- RB was so right
    let A ← ofType Γ l A
    let B ← ofType (Γ.snoc llen A) j B
    let p ← ofTerm Γ (max l j) p
    Part.assert (p ≫ s[max l j].tp = (s.polySig l j llen jlen).Sig B) fun p_tp =>
    return (s.polySig l j llen jlen).fst B p p_tp
  | .snd A B p, llen =>
    let i := synthLvl.go Γ.lvls A
    Part.assert (i < s.length + 1) fun ilen => do
    let A ← ofType Γ i A
    let B ← ofType (Γ.snoc ilen A) l B
    let p ← ofTerm Γ (max i l) p
    Part.assert (p ≫ s[max i l].tp = (s.polySig i l ilen llen).Sig B) fun p_tp =>
    return (s.polySig i l ilen llen).snd B p p_tp
  | .refl t, llen => do
    let t ← ofTerm Γ l t
    return (s.idIntro l llen).refl t rfl
  | .idRec t M r u h, llen =>
    let i := synthLvl.go Γ.lvls t
    Part.assert (i < s.length + 1) fun ilen => do
    let t ← ofTerm Γ i t
    let A := t ≫ s[i].tp
    let M ← ofType ((Γ.snoc ilen A).snoc ilen _) l M
    let r ← ofTerm Γ l r
    Part.assert _ fun r_tp => do
    let u ← ofTerm Γ i u
    Part.assert (u ≫ s[i].tp = A) fun u_tp => do
    let h ← ofTerm Γ i h
    Part.assert (h ≫ s[i].tp = (s.idIntro i ilen).Id t u rfl u_tp) fun h_tp => do
    return (s.idElim i l ilen llen).idRec t rfl _ rfl M r r_tp u u_tp h h_tp
  | .code t, llen =>
    match l, llen with
    | 0, _ => .none
    | k + 1, llen => do
      let A ← ofType Γ k t (by omega)
      return s.code (by omega) A
  | _, _ => .none

end

def ofCtx : Ctx χ → Part s.CObj
  | [] => return s.nilCObj
  | (A,l) :: Γ => do
    Part.assert (l < s.length + 1) fun llen => do
    let sΓ ← ofCtx Γ
    (I.ofType sΓ l A).bind fun sA =>
    return sΓ.snoc llen sA

@[simp]
theorem mem_ofType_pi {Γ l A B} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.pi A B) llen ↔
    ∃ i j, i = synthLvl.go Γ.lvls A ∧ j = synthLvl.go (i :: Γ.lvls) B ∧
    ∃ lij : l = max i j,
    have ilen : i < s.length + 1 := by> omega
    have jlen : j < s.length + 1 := by> omega
    ∃ (A' : Γ.fst ⟶ s[i].Ty), A' ∈ I.ofType Γ i A ∧
    ∃ (B' : ((Γ.snoc ilen A').fst) ⟶ s[j].Ty), B' ∈ I.ofType (Γ.snoc ilen A') j B ∧
    x = lij ▸ (s.polyPi i j ilen jlen).Pi B' := by
  dsimp only [ofType]; simp_part; constructor
  · rintro ⟨lij, h⟩; refine ⟨_, _, rfl, rfl, lij, ?_⟩; subst l; simp_part at h; exact h
  · rintro ⟨_, _, rfl, rfl, lij, h⟩; refine ⟨lij, ?_⟩; subst l; simp_part; exact h

@[simp]
theorem mem_ofType_sigma {Γ l A B} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.sigma A B) llen ↔
    ∃ i j, i = synthLvl.go Γ.lvls A ∧ j = synthLvl.go (i :: Γ.lvls) B ∧
    ∃ lij : l = max i j,
    have ilen : i < s.length + 1 := by> omega
    have jlen : j < s.length + 1 := by> omega
    ∃ (A' : Γ.fst ⟶ s[i].Ty), A' ∈ I.ofType Γ i A ∧
    ∃ (B' : ((Γ.snoc ilen A').fst) ⟶ s[j].Ty), B' ∈ I.ofType (Γ.snoc ilen A') j B ∧
    x = lij ▸ (s.polySig i j ilen jlen).Sig B' := by
  dsimp only [ofType]; simp_part; constructor
  · rintro ⟨lij, h⟩; refine ⟨_, _, rfl, rfl, lij, ?_⟩; subst l; simp_part at h; exact h
  · rintro ⟨_, _, rfl, rfl, lij, h⟩; refine ⟨lij, ?_⟩; subst l; simp_part; exact h

@[simp]
theorem mem_ofType_Id {Γ l A a b} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.Id A a b) llen ↔
    ∃ (A' : Γ.fst ⟶ s[l].Ty), A' ∈ I.ofType Γ l A ∧
    ∃ (a' : Γ.fst ⟶ s[l].Tm), a' ∈ I.ofTerm Γ l a ∧
    ∃ (b' : Γ.fst ⟶ s[l].Tm), b' ∈ I.ofTerm Γ l b ∧
    ∃ eq : a' ≫ s[l].tp = A',
    ∃ eq' : b' ≫ s[l].tp = A',
    x = (s.idIntro l llen).Id a' b' eq eq' := by
  dsimp only [ofType]; simp_part

@[simp]
theorem mem_ofType_el {Γ l t} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.el t) llen ↔
    ∃ llen : l < s.length,
    ∃ A : Γ.1 ⟶ s[l+1].Tm, A ∈ I.ofTerm Γ (l+1) t ∧
    ∃ A_tp : A ≫ s[l+1].tp = (s.homSucc l).wkU Γ.1,
    x = s.el llen A A_tp := by
  dsimp only [ofType]; simp_part

@[simp]
theorem ofTerm_bvar {Γ l i} {llen : l < s.length + 1} :
    I.ofTerm Γ l (.bvar i) llen = Γ.var llen i := rfl

@[simp]
theorem mem_ofTerm_ax {Γ c A l} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.ax c A) llen ↔
    A.isClosed = true ∧ l = synthLvl.go [] A ∧
    ∃ sc, I.ax c l = some sc ∧
    x = isTerminal.from Γ.1 ≫ sc := by
  dsimp only [ofTerm]
  rw [Part.mem_assert_iff]
  constructor
  · rintro ⟨h, hx⟩; refine ⟨h.1, h.2, ?_⟩; cases hc : I.ax c l <;> simp_all
  · rintro ⟨h1, h2, sc, hc, rfl⟩; refine ⟨⟨h1, h2⟩, ?_⟩; simp [hc]

@[simp]
theorem mem_ofTerm_lam {Γ l A e} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.lam A e) llen ↔
    ∃ i j, i = synthLvl.go Γ.lvls A ∧ j = synthLvl.go (i :: Γ.lvls) e ∧
    ∃ lij : l = max i j,
    have ilen : i < s.length + 1 := by> omega
    have jlen : j < s.length + 1 := by> omega
    ∃ (A' : Γ.1 ⟶ s[i].Ty), A' ∈ I.ofType Γ i A ∧
    ∃ (e' : ((Γ.snoc ilen A').1) ⟶ s[j].Tm), e' ∈ I.ofTerm (Γ.snoc ilen A') j e ∧
    x = lij ▸ (s.polyPi i j ilen jlen).lam (e' ≫ s[j].tp) e' rfl := by
  dsimp only [ofTerm]; simp_part; constructor
  · rintro ⟨lij, h⟩; refine ⟨_, _, rfl, rfl, lij, ?_⟩; subst l; simp_part at h; exact h
  · rintro ⟨_, _, rfl, rfl, lij, h⟩; refine ⟨lij, ?_⟩; subst l; simp_part; exact h

@[simp]
theorem mem_ofTerm_app {Γ l B f a} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.app B f a) llen ↔
    ∃ i, i = synthLvl.go Γ.lvls a ∧
    ∃ ilen : i < s.length + 1,
    ∃ f' : Γ.1 ⟶ s[max i l].Tm, f' ∈ I.ofTerm Γ (max i l) f ∧
    ∃ a' : Γ.1 ⟶ s[i].Tm, a' ∈ I.ofTerm Γ i a ∧
    ∃ A', ∃ eq : a' ≫ s[i].tp = A',
    ∃ B' : ((Γ.snoc ilen A').1) ⟶ s[l].Ty,
      B' ∈ I.ofType (Γ.snoc ilen A') l B ∧
    ∃ h, x = (s.polyPi i l ilen llen).app B' f' h a' eq := by
  dsimp only [ofTerm]; simp_part; simp only [exists_prop_eq']; constructor
  · rintro h; exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩; exact h

@[simp]
theorem mem_ofTerm_pair {Γ l B t u} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.pair B t u) llen ↔
    ∃ i j, i = synthLvl.go Γ.lvls t ∧ j = synthLvl.go Γ.lvls u ∧
    ∃ lij : l = max i j,
    have ilen : i < s.length + 1 := by> omega
    have jlen : j < s.length + 1 := by> omega
    ∃ t' : Γ.1 ⟶ s[i].Tm, t' ∈ I.ofTerm Γ i t ∧
    ∃ A', ∃ eq : t' ≫ s[i].tp = A',
    ∃ B' : ((Γ.snoc ilen A').1) ⟶ s[j].Ty,
      B' ∈ I.ofType (Γ.snoc ilen A') j B ∧
    ∃ u' : Γ.1 ⟶ s[j].Tm, u' ∈ I.ofTerm Γ j u ∧
    ∃ u_tp : u' ≫ s[j].tp = (s[i].sec _ t' eq) ≫ B',
    x = lij ▸ (s.polySig i j ilen jlen).pair B' t' eq u' u_tp := by
  dsimp only [ofTerm]; simp only [exists_prop_eq']; simp_part; constructor
  · rintro ⟨lij, h⟩; refine ⟨_, _, rfl, rfl, lij, ?_⟩; subst l; simp_part at h; exact h
  · rintro ⟨_, _, rfl, rfl, lij, h⟩; refine ⟨lij, ?_⟩; subst l; simp_part; exact h

@[simp]
theorem mem_ofTerm_fst {Γ l A B p} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.fst A B p) llen ↔
    ∃ j, j = synthLvl.go (l :: Γ.lvls) B ∧
    ∃ jlen : j < s.length + 1,
    ∃ (A' : Γ.fst ⟶ s[l].Ty), A' ∈ I.ofType Γ l A ∧
    ∃ B' : ((Γ.snoc llen A').1) ⟶ s[j].Ty,
      B' ∈ I.ofType (Γ.snoc llen A') j B ∧
    ∃ p' : Γ.1 ⟶ s[max l j].Tm, p' ∈ I.ofTerm Γ (max l j) p ∧
    ∃ p_tp : p' ≫ s[max l j].tp = (s.polySig l j llen jlen).Sig B',
    x = (s.polySig l j llen jlen).fst B' p' p_tp := by
  dsimp only [ofTerm]; simp_part; constructor
  · rintro h; exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩; exact h

@[simp]
theorem mem_ofTerm_snd {Γ l A B p} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.snd A B p) llen ↔
    ∃ i, i = synthLvl.go Γ.lvls A ∧
    ∃ ilen : i < s.length + 1,
    ∃ (A' : Γ.fst ⟶ s[i].Ty), A' ∈ I.ofType Γ i A ∧
    ∃ B' : ((Γ.snoc ilen A').1) ⟶ s[l].Ty,
      B' ∈ I.ofType (Γ.snoc ilen A') l B ∧
    ∃ p' : Γ.1 ⟶ s[max i l].Tm, p' ∈ I.ofTerm Γ (max i l) p ∧
    ∃ p_tp : p' ≫ s[max i l].tp = (s.polySig i l ilen llen).Sig B',
    x = (s.polySig i l ilen llen).snd B' p' p_tp := by
  dsimp only [ofTerm]; simp_part; constructor
  · rintro h; exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩; exact h

@[simp]
theorem mem_ofTerm_refl {Γ l t} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.refl t) llen ↔
    ∃ t' ∈ I.ofTerm Γ l t llen, x = (s.idIntro l llen).refl t' rfl := by
  dsimp only [ofTerm]; simp_part

@[simp]
theorem mem_ofTerm_idRec {Γ l t M r u h} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.idRec t M r u h) llen ↔
    ∃ i, i = synthLvl.go Γ.lvls t ∧
    ∃ ilen : i < s.length + 1,
    ∃ t' : Γ.1 ⟶ s[i].Tm, t' ∈ I.ofTerm Γ i t ∧
    ∃ A' : Γ.1 ⟶ s[i].Ty, ∃ t_tp : t' ≫ s[i].tp = A',
    ∃ I', ∃ I_eq : I' = (s.idIntro i ilen).weakenId t' t_tp,
    ∃ M' : ((Γ.snoc ilen A').snoc ilen I').1 ⟶ s[l].Ty,
      M' ∈ I.ofType ((Γ.snoc ilen A').snoc ilen I') l M ∧
    ∃ r' : Γ.1 ⟶ s[l].Tm, r' ∈ I.ofTerm Γ l r ∧
    ∃ r_tp,
    ∃ u' : Γ.1 ⟶ s[i].Tm, u' ∈ I.ofTerm Γ i u ∧
    ∃ u_tp : u' ≫ s[i].tp = A',
    ∃ h' : Γ.1 ⟶ s[i].Tm, h' ∈ I.ofTerm Γ i h ∧
    ∃ h_tp : h' ≫ s[i].tp = (s.idIntro i ilen).Id t' u' t_tp u_tp,
    x = (s.idElim i l ilen llen).idRec t' t_tp I' I_eq M' r' r_tp u' u_tp h' h_tp := by
  dsimp only [ofTerm]; simp_part; simp only [exists_prop_eq']; constructor
  · rintro ⟨ilen, t', ht, h⟩
    exact ⟨_, rfl, ilen, t', ht, _, rfl, h⟩
  · rintro ⟨_, rfl, ilen, t', ht, _, rfl, h⟩
    exact ⟨ilen, t', ht, h⟩

@[simp]
theorem mem_ofTerm_code {Γ l t} {llen : l < s.length + 1} {x} :
    x ∈ I.ofTerm Γ l (.code t) llen ↔
    ∃ i, ∃ li : l = i + 1,
    ∃ (t' : Γ.fst ⟶ s[i].Ty), t' ∈ I.ofType Γ i t ∧
    x = li ▸ s.code (by> omega) t' := by
  dsimp only [ofTerm]; cases l <;> simp

@[simp]
theorem mem_ofType_univ {Γ l i} {llen : l < s.length + 1} {x} :
    x ∈ I.ofType Γ l (.univ i) llen ↔
    ∃ li : l = i + 1,
    x = li ▸ (s.homSucc i).wkU Γ.1 := by
  dsimp only [ofType]; simp_part; exact exists_congr fun _ => by subst l; simp_part

@[simp] theorem ofCtx_nil : I.ofCtx [] = s.nilCObj := rfl

@[simp]
theorem mem_ofCtx_snoc {Γ A l sΓ'} : sΓ' ∈ I.ofCtx ((A,l) :: Γ) ↔
    ∃ sΓ ∈ I.ofCtx Γ, ∃ llen, ∃ sA ∈ I.ofType sΓ l A llen, sΓ' = sΓ.snoc llen sA := by
  simp only [ofCtx, Part.pure_eq_some, Part.bind_eq_bind, Part.mem_assert_iff, Part.mem_bind_iff,
    Part.mem_some_iff]
  tauto

theorem ofCtx_lvls {Γ sΓ} (hΓ : sΓ ∈ I.ofCtx Γ) : sΓ.lvls = Γ.map (·.2) := by
  induction Γ generalizing sΓ with
  | nil => simp at hΓ; subst hΓ; rfl
  | cons p Γ ih =>
    rcases p with ⟨A, l⟩
    obtain ⟨sΓ', hΓ', llen, sA, _, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ
    simp only [UHomSeq.CObj.lvls_snoc, List.map_cons, ih hΓ']

theorem ofType_ofTerm_synthLvl (e : Expr χ) :
    (∀ {Γ l llen x}, x ∈ I.ofType Γ l e llen → l = synthLvl.go Γ.lvls e) ∧
    (∀ {Γ l llen x}, x ∈ I.ofTerm Γ l e llen → l = synthLvl.go Γ.lvls e) := by
  induction e with
  | ax c A =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨hcl, hl, _⟩ := I.mem_ofTerm_ax.1 H
      rw [synthLvl.go, synthLvl_go_of_isClosed A hcl, synthLvl] at *
      exact hl
  | bvar i =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · exact (Γ.var_lvls llen i H).symm
  | pi A B =>
    constructor <;> intro Γ l llen x H
    · obtain ⟨_, _, rfl, rfl, lij, _⟩ := I.mem_ofType_pi.1 H; exact lij
    · cases Part.notMem_none _ H
  | sigma A B =>
    constructor <;> intro Γ l llen x H
    · obtain ⟨_, _, rfl, rfl, lij, _⟩ := I.mem_ofType_sigma.1 H; exact lij
    · cases Part.notMem_none _ H
  | Id A a b ihA =>
    constructor <;> intro Γ l llen x H
    · obtain ⟨_, hA, _⟩ := I.mem_ofType_Id.1 H; exact ihA.1 hA
    · cases Part.notMem_none _ H
  | univ i =>
    constructor <;> intro Γ l llen x H
    · obtain ⟨li, _⟩ := I.mem_ofType_univ.1 H; exact li
    · cases Part.notMem_none _ H
  | el t iht =>
    constructor <;> intro Γ l llen x H
    · obtain ⟨_, _, hA, _⟩ := I.mem_ofType_el.1 H
      have := iht.2 hA; simp only [synthLvl.go]; omega
    · cases Part.notMem_none _ H
  | lam A b =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨_, _, rfl, rfl, lij, _⟩ := I.mem_ofTerm_lam.1 H; exact lij
  | app B f a ihB =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨_, rfl, _, _, _, _, _, _, _, _, hB, _⟩ := I.mem_ofTerm_app.1 H
      exact ihB.1 hB
  | pair B t u =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨_, _, rfl, rfl, lij, _⟩ := I.mem_ofTerm_pair.1 H; exact lij
  | fst A B p ihA =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨_, rfl, _, _, hA, _⟩ := I.mem_ofTerm_fst.1 H
      exact ihA.1 hA
  | snd A B p _ ihB =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨_, rfl, _, _, _, _, hB, _⟩ := I.mem_ofTerm_snd.1 H
      exact ihB.1 hB
  | refl t iht =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨_, ht, _⟩ := I.mem_ofTerm_refl.1 H
      exact iht.2 ht
  | idRec t M r u h _ _ ihr =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨_, rfl, _, _, _, _, _, _, _, _, _, _, hr, _⟩ := I.mem_ofTerm_idRec.1 H
      exact ihr.2 hr
  | code A ihA =>
    constructor <;> intro Γ l llen x H
    · cases Part.notMem_none _ H
    · obtain ⟨_, rfl, _, hA, _⟩ := I.mem_ofTerm_code.1 H
      have := ihA.1 hA; simp only [synthLvl.go]; omega

/-! ## Semantic substitutions -/

/-- An inductive characterization of those semantic substitutions
that appear in syntactic operations.
We use this as an auxiliary device
in the proof of semantic substitution admissibility.

The family with `full = false` characterizes renamings,
whereas `full = true` contains general substitutions
but where composition is limited to renamings on the left. -/
inductive CSb : (Δ Γ : s.CObj) → (Δ.1 ⟶ Γ.1) → (full : Bool := true) → Type _ where
  | id Γ (full : Bool := true) : CSb Γ Γ (𝟙 _) full
  | wk {Γ : s.CObj} {l} (llen : l < s.length + 1) (A : Γ.1 ⟶ s[l].Ty)
    (full : Bool := true) : CSb (Γ.snoc llen A) Γ (s[l].disp A) full
  | comp {Θ Δ Γ : s.CObj} {σ τ full} : CSb Θ Δ σ false → CSb Δ Γ τ full → CSb Θ Γ (σ ≫ τ) full
  | snoc' {Δ Γ : s.CObj} {σ full} (_ : CSb Δ Γ σ full) {l} (llen : l < s.length + 1)
    (A : Γ.1 ⟶ s[l].Ty) (e) (hf : ¬full → ∃ i, e = .bvar i)
    {se : Δ.1 ⟶ s[l].Tm} (eq : se ≫ s[l].tp = σ ≫ A)
    (H : se ∈ I.ofTerm Δ l e) :
    CSb Δ (Γ.snoc llen A) (s[l].substCons σ A se eq) full

namespace CSb
variable {I : Interpretation χ s}

def toSb {Δ Γ σ full} : I.CSb Δ Γ σ full → Nat → Expr χ
  | .id _ _ => .bvar
  | .wk _ _ _ => Expr.wk
  | .comp σ τ => Expr.comp σ.toSb τ.toSb
  | .snoc' σ _ _ e _ _ _ => Expr.snoc σ.toSb e

theorem toSb_is_bvar {Δ Γ σ} : ∀ (sσ : I.CSb Δ Γ σ false) i, ∃ j, sσ.toSb i = .bvar j
  | .id _ _, _ => ⟨_, rfl⟩
  | .wk _ _ _, _ => by simp [toSb]
  | .comp σ τ, i => by
    have ⟨j, eq⟩ := toSb_is_bvar τ i
    have ⟨k, eq'⟩ := toSb_is_bvar σ j
    simp [toSb, Expr.comp, eq, Expr.subst, eq']
  | .snoc' σ _ _ e hf _ _, i => by
    cases i <;> simp [toSb, Expr.snoc]
    · apply hf; simp
    · apply toSb_is_bvar

variable {Δ Γ : s.CObj} {σ : Δ.1 ⟶ Γ.1} {full : Bool}
  {l : Nat} (llen : l < s.length + 1)

def snoc (sσ : I.CSb Δ Γ σ) {l} (llen : l < s.length + 1)
    (A : Γ.1 ⟶ s[l].Ty) (e)
    {se : Δ.1 ⟶ s[l].Tm} (eq : se ≫ s[l].tp = σ ≫ A)
    (H : se ∈ I.ofTerm Δ l e) :
    I.CSb Δ (Γ.snoc llen A) (s[l].substCons σ A se eq) :=
  snoc' sσ llen A e (by simp) eq H

@[simp] theorem snoc_toSb (sσ : I.CSb Δ Γ σ) {l} (llen : l < s.length + 1)
    (A : Γ.1 ⟶ s[l].Ty) (e)
    {se : Δ.1 ⟶ s[l].Tm} (eq : se ≫ s[l].tp = σ ≫ A)
    (H : se ∈ I.ofTerm Δ l e) :
    (snoc sσ llen A e eq H).toSb = Expr.snoc sσ.toSb e := rfl

def sub1 {se : Γ.1 ⟶ s[l].Tm}
    (A : Γ.1 ⟶ s[l].Ty) (e) (eq : se ≫ s[l].tp = A) (H : se ∈ I.ofTerm Γ l e) :
    I.CSb Γ (Γ.snoc llen A) (s[l].sec A se eq) :=
  (CSb.id Γ).snoc llen A e (by simp [eq]) H

@[simp] theorem sub1_toSb {se : Γ.1 ⟶ s[l].Tm}
    (A : Γ.1 ⟶ s[l].Ty) (e) (eq : se ≫ s[l].tp = A) (H : se ∈ I.ofTerm Γ l e) :
    (sub1 llen A e eq H).toSb = Expr.toSb e := by
  rfl

def up {Δ Γ σ full} (sσ : I.CSb Δ Γ σ full)
    {l} (llen : l < s.length + 1) (A : Γ.1 ⟶ s[l].Ty)
    (A' := σ ≫ A) (eq : σ ≫ A = A' := by rfl) :
    I.CSb (Δ.snoc llen A') (Γ.snoc llen A) (s[l].substWk σ A _ eq) full := by
  refine ((CSb.wk _ _ false).comp sσ).snoc' _ _ (.bvar 0) (by simp) _ ?_
  simp [UHomSeq.CObj.var, UHomSeq.ExtSeq.var, Part.assert_pos rfl]

@[simp] theorem up_toSb {Δ Γ σ full} (sσ : I.CSb Δ Γ σ full)
     {l} {llen : l < s.length + 1} {A A'} {eq : σ ≫ A = A'} :
    (up sσ llen A _ eq).toSb = Expr.up sσ.toSb := by
  simp [up, toSb, Expr.up_eq_snoc]

private theorem up2_toSb {Δ Γ σ full} (sσ : I.CSb Δ Γ σ full)
    {l₁ l₂} {llen₁ : l₁ < s.length + 1} {llen₂ : l₂ < s.length + 1}
    {A₁ A₁' eq₁ A₂ A₂' eq₂} :
    ((sσ.up llen₁ A₁ A₁' eq₁).up llen₂ A₂ A₂' eq₂).toSb = Expr.up (Expr.up sσ.toSb) := by
  simp

end CSb

/-! ## Admissibility of substitution -/

open UHomSeq PolymorphicSigma PolymorphicPi PolymorphicIdIntro PolymorphicIdElim


theorem mem_ofType_ofTerm_subst' {full}
    (IH : full = true → ∀ {Δ Γ l} (llen : l < s.length + 1) {sσ} (σ : I.CSb Δ Γ sσ false) {se e},
      se ∈ I.ofTerm Γ l e llen → sσ ≫ se ∈ I.ofTerm Δ l (Expr.subst σ.toSb e) llen)
    {e l} (llen : l < s.length + 1)
    {Δ Γ : s.CObj} {sσ} (σ : I.CSb Δ Γ sσ full) {σ'} (eq : σ.toSb = σ') :
    (∀ {sA}, sA ∈ I.ofType Γ l e llen →
      sσ ≫ sA ∈ I.ofType Δ l (Expr.subst σ' e) llen) ∧
    (∀ {se}, se ∈ I.ofTerm Γ l e llen →
      sσ ≫ se ∈ I.ofTerm Δ l (Expr.subst σ' e) llen) := by
  subst σ'
  induction e generalizing Δ Γ l <;>
    (constructor <;> [intro sA H; intro se H] <;> try cases Part.notMem_none _ H)
  case pi.left ihA ihB =>
    obtain ⟨i, j, hi, hj, rfl, H⟩ := I.mem_ofType_pi.1 H; simp at H llen
    obtain ⟨A, hA, B, hB, rfl⟩ := H; clear H
    have hA' := (ihA llen.1 σ).1 hA
    have hB' := CSb.up_toSb σ ▸ (ihB llen.2 (σ.up llen.1 A)).1 hB
    have h1 := (I.ofType_ofTerm_synthLvl _).1 hA'
    have h2 := (I.ofType_ofTerm_synthLvl _).1 hB'
    simp only [Expr.subst, ← Pi_comp, mem_ofType_pi]
    simp only [UHomSeq.CObj.lvls_snoc] at h2
    exact ⟨i, j, h1, h2, rfl, _, hA', _, hB', rfl⟩
  case sigma.left ihA ihB =>
    obtain ⟨i, j, hi, hj, rfl, H⟩ := I.mem_ofType_sigma.1 H; simp at H llen
    obtain ⟨A, hA, B, hB, rfl⟩ := H; clear H
    have hA' := (ihA llen.1 σ).1 hA
    have hB' := CSb.up_toSb σ ▸ (ihB llen.2 (σ.up llen.1 A)).1 hB
    have h1 := (I.ofType_ofTerm_synthLvl _).1 hA'
    have h2 := (I.ofType_ofTerm_synthLvl _).1 hB'
    simp only [Expr.subst, ← Sig_comp, mem_ofType_sigma]
    simp only [UHomSeq.CObj.lvls_snoc] at h2
    exact ⟨i, j, h1, h2, rfl, _, hA', _, hB', rfl⟩
  case Id.left ihA iha ihb =>
    obtain := I.mem_ofType_Id.1 H; simp at H llen
    obtain ⟨A, hA, a, ha, b, hb, eq, eq', rfl⟩ := H
    simp only [Expr.subst, ← Id_comp, mem_ofType_Id]
    refine ⟨_, (ihA llen σ).1 hA, _, (iha llen σ).2 ha, _, (ihb llen σ).2 hb, ?_, ?_, rfl⟩
      <;> simp [eq, eq']
  case el.left ih =>
    obtain ⟨llen', A, hA, tp, rfl⟩ := I.mem_ofType_el.1 H
    simp only [Expr.subst, mem_ofType_el, UHomSeq.comp_el, exists_true_left, llen']
    exact ⟨_, (ih (by omega) σ).2 hA, by simp [tp], rfl⟩
  case univ.left =>
    obtain ⟨rfl, H⟩ := I.mem_ofType_univ.1 H; simp at H llen; subst H
    simp only [Expr.subst, mem_ofType_univ, exists_true_left, UHom.comp_wkU]

  case ax c A =>
    simp only [Expr.subst, mem_ofTerm_ax] at H ⊢
    obtain ⟨hcl, hl, sc, ceq, ueq⟩ := H
    rw [Expr.subst_of_isClosed _ hcl]
    exact ⟨hcl, hl, sc, ceq, by simp [ueq]⟩
  case bvar i =>
    simp [ofTerm_bvar] at H
    simp [Expr.subst]
    induction σ generalizing i with simp [CSb.toSb, *]
    | wk => exact CObj.mem_var_succ.2 ⟨_, H, rfl⟩
    | @comp _ _ _ _ _ full σ τ ih1 ih2 =>
      simp [Expr.comp]
      cases full with
      | false =>
        simp at ih1 ih2; clear IH
        have ⟨j, eq⟩ := CSb.toSb_is_bvar τ i
        simp [eq, Expr.subst]
        refine ih1 _ ?_
        rw [← ofTerm_bvar, ← eq]
        exact ih2 _ H
      | true => exact IH rfl _ _ (ih2 IH _ H)
    | snoc' _ _ _ _ _ _ _ ih1 =>
      induction i with
      | zero =>
        obtain ⟨rfl, H⟩ := CObj.mem_var_zero.1 H
        simp at H; subst H; simpa
      | succ i ih2 =>
        obtain ⟨_, H', rfl⟩ := CObj.mem_var_succ.1 H
        simp [ih1 IH i H']
  case lam ihA ihB =>
    obtain ⟨i, j, hi, hj, rfl, H⟩ := I.mem_ofTerm_lam.1 H; simp at H llen
    obtain ⟨A, hA, B, hB, rfl⟩ := H; clear H
    have hA' := (ihA llen.1 σ).1 hA
    have hB' := CSb.up_toSb σ ▸ (ihB llen.2 (σ.up llen.1 A)).2 hB
    have h1 := (I.ofType_ofTerm_synthLvl _).1 hA'
    have h2 := (I.ofType_ofTerm_synthLvl _).2 hB'
    simp only [Expr.subst, mem_ofTerm_lam, ← lam_comp, ← Category.assoc]
    simp only [UHomSeq.CObj.lvls_snoc] at h2
    exact ⟨i, j, h1, h2, rfl, _, hA', _, hB', rfl⟩
  case app ihB ihf iha =>
    obtain ⟨i, hi, llen', f, hf, a, ha, _, rfl, B, hB, eq, rfl⟩ := I.mem_ofTerm_app.1 H
    have ha' := (iha llen' σ).2 ha
    have h1 := (I.ofType_ofTerm_synthLvl _).2 ha'
    simp only [Expr.subst, mem_ofTerm_app, ← app_comp, ← Category.assoc]
    have hilen : synthLvl.go Γ.lvls _ < s.length + 1 := hi ▸ llen'
    refine ⟨i, h1, llen', _, (ihf (by omega) σ).2 hf, _, ha', _, rfl, _,
      CSb.up_toSb σ ▸ (ihB llen (σ.up llen' _ _ (Category.assoc ..).symm)).1 hB, ?_, rfl⟩
    simp [*, Pi_comp]
  case pair ihB iht ihu =>
    obtain ⟨i, j, hi, hj, rfl, H⟩ := I.mem_ofTerm_pair.1 H; simp at H llen
    obtain ⟨t, ht, B, hB, u, hu, eq, rfl⟩ := H; clear H
    have ht' := (iht llen.1 σ).2 ht
    have hu' := (ihu llen.2 σ).2 hu
    have h1 := (I.ofType_ofTerm_synthLvl _).2 ht'
    have h2 := (I.ofType_ofTerm_synthLvl _).2 hu'
    simp only [Expr.subst, ← pair_comp, mem_ofTerm_pair, ← Category.assoc]
    refine ⟨i, j, h1, h2, rfl, _, ht', _, rfl, _,
      CSb.up_toSb σ ▸ (ihB llen.2 (σ.up llen.1 _ _ (Category.assoc ..).symm)).1 hB,
      _, hu', ?_, rfl⟩
    simp [eq, reassoc_of% comp_sec]
    congr 2 <;> try simp
    congr 1 <;> simp
  case fst ihA ihB ihp =>
    obtain ⟨j, hj, jlen, A, hA, B, hB, p, hp, eq, rfl⟩ := I.mem_ofTerm_fst.1 H
    have hA' := (ihA llen σ).1 hA
    have hB' := CSb.up_toSb σ ▸ (ihB jlen (σ.up llen _)).1 hB
    have h2 := (I.ofType_ofTerm_synthLvl _).1 hB'
    simp only [Expr.subst, ← fst_comp, mem_ofTerm_fst]
    simp only [UHomSeq.CObj.lvls_snoc] at h2
    have hjlen : synthLvl.go (l :: Γ.lvls) _ < s.length + 1 := hj ▸ jlen
    refine ⟨j, h2, jlen, _, hA', _, hB', _, (ihp (by omega) σ).2 hp, ?_, rfl⟩
    simp [*, Sig_comp]
  case snd ihA ihB ihp =>
    obtain ⟨i, hi, ilen, A, hA, B, hB, p, hp, eq, rfl⟩ := I.mem_ofTerm_snd.1 H
    have hA' := (ihA ilen σ).1 hA
    have h1 := (I.ofType_ofTerm_synthLvl _).1 hA'
    simp only [Expr.subst, ← snd_comp, mem_ofTerm_snd]
    have hilen : synthLvl.go Γ.lvls _ < s.length + 1 := hi ▸ ilen
    refine ⟨i, h1, ilen, _, hA', _,
      CSb.up_toSb σ ▸ (ihB llen (σ.up ilen _)).1 hB,
      _, (ihp (by omega) σ).2 hp, ?_, rfl⟩
    simp [*, Sig_comp]
  case refl iht =>
    obtain ⟨t, ht, rfl⟩ := I.mem_ofTerm_refl.1 H
    simp only [Expr.subst, ← refl_comp, mem_ofTerm_refl]
    exact ⟨_, (iht llen σ).2 ht, rfl⟩
  case idRec iht ihM ihr ihu ihh =>
    obtain ⟨i, hi, ilen, t, ht, A, Aeq, I', Ieq, M, hM, r, hr, rtp, u, hu, utp, h, hh, htp, rfl⟩ :=
      I.mem_ofTerm_idRec.1 H
    have ht' := (iht ilen σ).2 ht
    have h1 := (I.ofType_ofTerm_synthLvl _).2 ht'
    simp only [Expr.subst, mem_ofTerm_idRec]
    refine ⟨i, h1, ilen, _, ht', sσ ≫ A, by simp [Aeq], ?_⟩
    refine ⟨substWk _ sσ _ ≫ I', by simp [Ieq, ← Id_comp], ?_⟩
    refine ⟨substWk _ (substWk _ sσ _) _ ≫ M,
      CSb.up2_toSb σ ▸ (ihM llen ((σ.up ilen _).up ilen _ _ _)).1 hM, ?_⟩
    refine ⟨_, (ihr llen σ).2 hr, _,
      _, (ihu ilen σ).2 hu, _,
      _, (ihh ilen σ).2 hh, _,
      (idRec_comp (I_eq := Ieq) ..).symm⟩
  case code ihA =>
    obtain ⟨l, rfl, H⟩ := I.mem_ofTerm_code.1 H; simp at H llen
    obtain ⟨A, hA, rfl⟩ := H; clear H
    simp only [Expr.subst, UHomSeq.comp_code, mem_ofTerm_code]
    refine ⟨_, rfl, _, (ihA (by omega) σ).1 hA, ?_⟩; simp

-- FIXME: I think `_ ∈ ofType/ofTerm _ l .. ⇒ l < s.length + 1`,
-- so we should be able to drop that argument everywhere;
-- semantic terms are 'well-universed'.

theorem mem_ofType_ofTerm_subst {e l} (llen : l < s.length + 1)
    {Δ Γ : s.CObj} {sσ full} (σ : I.CSb Δ Γ sσ full) {σ'} (eq : σ.toSb = σ') :
    (∀ {sA}, sA ∈ I.ofType Γ l e llen →
      sσ ≫ sA ∈ I.ofType Δ l (Expr.subst σ' e) llen) ∧
    (∀ {se}, se ∈ I.ofTerm Γ l e llen →
      sσ ≫ se ∈ I.ofTerm Δ l (Expr.subst σ' e) llen) := by
  refine I.mem_ofType_ofTerm_subst' (fun _ _ _ _ llen sσ σ se i => ?_) llen σ eq
  exact (I.mem_ofType_ofTerm_subst' (by simp) llen σ rfl).2

theorem mem_ofType_wk {e l l' hl} (hl' : l' < s.length + 1)
    {Γ : s.CObj} {X : Γ.1 ⟶ s[l'].Ty}
    {se} (H : se ∈ I.ofType Γ l e hl) :
    (s[l'].disp X) ≫ se ∈ I.ofType (Γ.snoc hl' X) l (Expr.subst Expr.wk e) hl :=
  (I.mem_ofType_ofTerm_subst hl (.wk hl' X) rfl).1 H

theorem mem_ofType_of_isClosed {e l} (e_cl : e.isClosed)
    (Γ : s.CObj) (hl : l < s.length + 1) {se} (se_mem : se ∈ I.ofType s.nilCObj l e hl) :
    isTerminal.from Γ.1 ≫ se ∈ I.ofType Γ l e hl := by
  rcases Γ with ⟨_, ext⟩
  induction ext
  · dsimp only [UHomSeq.nilCObj] at se_mem ⊢
    rw [show isTerminal.from ChosenTerminal.terminal = 𝟙 _ from isTerminal.hom_ext _ _,
      Category.id_comp]
    exact se_mem
  · rename_i l' _ llen' X se_mem
    have := I.mem_ofType_wk (X := X) (by omega) se_mem
    rw [e.subst_of_isClosed _ e_cl] at this
    rwa [show isTerminal.from (⟨s[l'].ext X, _⟩ : s.CObj).1 =
      s[l'].disp X ≫ isTerminal.from _ from isTerminal.hom_ext _ _, Category.assoc]

theorem mem_ofTerm_wk {e l l' hl} (hl' : l' < s.length + 1)
    {Γ : s.CObj} {X : Γ.1 ⟶ s[l'].Ty}
    {se} (H : se ∈ I.ofTerm Γ l e hl) :
    (s[l'].disp X) ≫ se ∈ I.ofTerm (Γ.snoc hl' X) l (Expr.subst Expr.wk e) hl :=
  (I.mem_ofType_ofTerm_subst hl (.wk hl' X) rfl).2 H

theorem mem_ofType_toSb {e l l' hl} (hl' : l' < s.length + 1)
    {Γ : s.CObj} {A : Γ.1 ⟶ s[l'].Ty}
    {a sa} (ha : sa ∈ I.ofTerm Γ l' a hl') (eq : sa ≫ s[l'].tp = A)
    {se} (H : se ∈ I.ofType (Γ.snoc hl' A) l e hl) :
    (s[l'].sec A sa eq) ≫ se ∈ I.ofType Γ l (Expr.subst a.toSb e) hl :=
  (I.mem_ofType_ofTerm_subst hl (.sub1 _ _ _ eq ha) (by simp)).1 H

theorem mem_ofTerm_toSb {e l l' hl} (hl' : l' < s.length + 1)
    {Γ : s.CObj} {A : Γ.1 ⟶ s[l'].Ty}
    {a sa} (ha : sa ∈ I.ofTerm Γ l' a hl') (eq : sa ≫ s[l'].tp = A)
    {se} (H : se ∈ I.ofTerm (Γ.snoc hl' A) l e hl) :
    (s[l'].sec A sa eq) ≫ se ∈ I.ofTerm Γ l (Expr.subst a.toSb e) hl :=
  (I.mem_ofType_ofTerm_subst hl (.sub1 _ _ _ eq ha) (by simp)).2 H

theorem mem_ofType_snoc_toSb {e l l'} (hl : l < s.length + 1) (hl' : l' < s.length + 1)
    {Γ : s.CObj} {A : Γ.1 ⟶ s[l'].Ty} {I' : (Γ.snoc hl' A).1 ⟶ s[l'].Ty}
    {a sa b sb} (ha : sa ∈ I.ofTerm Γ l' a hl') (atp : sa ≫ s[l'].tp = A)
    (hb : sb ∈ I.ofTerm Γ l' b hl') (btp : sb ≫ s[l'].tp = s[l'].sec A sa atp ≫ I')
    {sM} (hM : sM ∈ I.ofType ((Γ.snoc hl' A).snoc hl' I') l e hl) :
    s[l'].substCons (s[l'].sec A sa atp) I' sb btp ≫ sM ∈
      I.ofType Γ l (Expr.subst (.snoc a.toSb b) e) hl :=
  (I.mem_ofType_ofTerm_subst hl (.snoc (.sub1 hl' A a atp ha) hl' I' b btp hb) (by simp)).1 hM

private theorem mem_ofType_up {e l l' hl} (hl' : l' < s.length + 1)
    {Γ : s.CObj} {A : Γ.1 ⟶ s[l'].Ty} {sB} (hB : sB ∈ I.ofType (Γ.snoc hl' A) l e hl) :
    s[l'].substWk (s[l'].disp A) A ≫ sB ∈
      I.ofType ((Γ.snoc hl' A).snoc hl' (s[l'].disp A ≫ A)) l
        (Expr.subst (Expr.up Expr.wk) e) hl :=
  (I.mem_ofType_ofTerm_subst hl (.up (.wk hl' A) hl' A _ rfl) (CSb.up_toSb _)).1 hB

/-! ## Soundness of interpretation -/

theorem tp_sound {Γ i A l} (H : Lookup Γ i A l) {sΓ} (hΓ : sΓ ∈ I.ofCtx Γ) :
    ∃ llen, ∃ sA ∈ sΓ.tp llen i, sA ∈ I.ofType sΓ l A llen := by
  induction H generalizing sΓ with
  | zero =>
    obtain ⟨_, hΓ', llen, _, hB, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ
    exact ⟨llen, _, Part.mem_assert rfl (Part.mem_some _), I.mem_ofType_wk _ hB⟩
  | succ _ _ ih =>
    obtain ⟨_, hΓ', _, _, hB, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ
    obtain ⟨llen, _, htp, hA⟩ := ih hΓ'
    exact ⟨llen, _, Part.mem_bind htp (Part.mem_some _), I.mem_ofType_wk _ hA⟩

theorem var_sound {Γ i A l} (H : Lookup Γ i A l) {sΓ} (hΓ : sΓ ∈ I.ofCtx Γ) :
    ∃ llen, ∃ st ∈ sΓ.var llen i, st ≫ s[l].tp ∈ I.ofType sΓ l A llen := by
  have ⟨llen, _, h1, h2⟩ := I.tp_sound H hΓ
  simp [← UHomSeq.CObj.var_tp] at h1
  obtain ⟨_, h1, rfl⟩ := h1
  exact ⟨llen, _, h1, h2⟩

/- The inductive soundness proof takes very long to typecheck,
so we state the inductive hypotheses as definitions
and break the inductive cases out into many small lemmas. -/

def WfCtxIH Γ := ∃ sΓ, sΓ ∈ I.ofCtx Γ
def WfTpIH Γ l A := ∃ sΓ ∈ I.ofCtx Γ, ∃ llen, ∃ sA, sA ∈ I.ofType sΓ l A llen
def EqTpIH Γ l A B := ∃ sΓ ∈ I.ofCtx Γ, ∃ llen,
  ∃ sA ∈ I.ofType sΓ l A llen, sA ∈ I.ofType sΓ l B llen
def WfTmIH Γ l A t := ∃ sΓ ∈ I.ofCtx Γ, ∃ llen,
  ∃ sA ∈ I.ofType sΓ l A llen, ∃ st ∈ I.ofTerm sΓ l t llen, st ≫ s[l].tp = sA
def EqTmIH Γ l A t u := ∃ sΓ ∈ I.ofCtx Γ, ∃ llen,
  ∃ sA ∈ I.ofType sΓ l A llen, ∃ st ∈ I.ofTerm sΓ l t llen,
    st ∈ I.ofTerm sΓ l u llen ∧ st ≫ s[l].tp = sA

variable {I}

theorem EqTpIH.left {Γ l A B} : I.EqTpIH Γ l A B → I.WfTpIH Γ l A
  | ⟨_, hΓ, _, _, hA, _⟩ => ⟨_, hΓ, _, _, hA⟩

theorem WfTpIH.refl {Γ l A} : I.WfTpIH Γ l A → I.EqTpIH Γ l A A
  | ⟨_, hΓ, _, _, hA⟩ => ⟨_, hΓ, _, _, hA, hA⟩

theorem EqTpIH.symm {Γ A A' l} : I.EqTpIH Γ l A A' → I.EqTpIH Γ l A' A
  | ⟨_, hΓ, hl, _, hA, hA'⟩ => ⟨_, hΓ, hl, _, hA', hA⟩

theorem EqTmIH.left {Γ l A t u} : I.EqTmIH Γ l A t u → I.WfTmIH Γ l A t
  | ⟨_, hΓ, _, _, hA, _, ht, _, eq⟩ => ⟨_, hΓ, _, _, hA, _, ht, eq⟩

theorem WfTmIH.refl {Γ l A t} : I.WfTmIH Γ l A t → I.EqTmIH Γ l A t t
  | ⟨_, hΓ, _, _, hA, _, ht, eq⟩ => ⟨_, hΓ, _, _, hA, _, ht, ht, eq⟩

theorem EqTmIH.symm {Γ l A t u} : I.EqTmIH Γ l A t u → I.EqTmIH Γ l A u t
  | ⟨_, hΓ, _, _, hA, _, ht, hu, tp⟩ => ⟨_, hΓ, _, _, hA, _, hu, ht, tp⟩

theorem WfCtxIH.nil : I.WfCtxIH [] := by simp [WfCtxIH]

theorem WfCtxIH.snoc {Γ A l} : I.WfTpIH Γ l A → I.WfCtxIH ((A, l) :: Γ)
  | ⟨_, hΓ, llen, _, hA⟩ => ⟨_, I.mem_ofCtx_snoc.2 ⟨_, hΓ, llen, _, hA, rfl⟩⟩

theorem WfTpIH.univ {E : Axioms χ} (slen : E.uMax ≤ s.length) {Γ l} (_ : l < E.uMax) :
    I.WfCtxIH Γ → I.WfTpIH Γ (l + 1) (Expr.univ l)
  | ⟨_, hΓ⟩ => ⟨_, hΓ, by omega, _, I.mem_ofType_univ.2 ⟨rfl, rfl⟩⟩

private theorem ofCtx_id_bvar {Γ : Ctx χ} {A t : Expr χ} {l : Nat}
    {sΓ sΓ' : s.CObj} {llen : l < s.length + 1}
    {sA : sΓ.1 ⟶ s[l].Ty} {st : sΓ.1 ⟶ s[l].Tm}
    (hΓ : sΓ ∈ I.ofCtx Γ) (hA : sA ∈ I.ofType sΓ l A llen)
    (ht : st ∈ I.ofTerm sΓ l t llen) (ttp : st ≫ s[l].tp = sA)
    (hΓ' : sΓ' ∈ I.ofCtx ((.Id (.subst .wk A) (.subst .wk t) (.bvar 0), l) :: (A, l) :: Γ)) :
    sΓ' = (sΓ.snoc llen sA).snoc llen ((s.idIntro l llen).weakenId st ttp) := by
  obtain ⟨_, hΓ'', _, B, hB, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
  obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ''
  part_unique
  obtain ⟨_, sA', _, st', _, hv, stp, vtp, Beq⟩ := I.mem_ofType_Id.1 hB
  have sAeq := Part.mem_unique sA' (I.mem_ofType_wk _ hA)
  have := I.mem_ofTerm_wk (X := sA) llen ht
  part_unique
  obtain ⟨_, hv⟩ := CObj.mem_var_zero.1 (I.ofTerm_bvar ▸ hv :); simp at hv; subst hv
  have : B = (s.idIntro l llen).weakenId st ttp := by simp [Beq, sAeq]
  subst this
  rfl

theorem EqTpIH.pi {Γ A A' B B' l l'} :
    I.EqTpIH Γ l A A' → I.EqTpIH ((A, l) :: Γ) l' B B' →
    I.EqTpIH Γ (max l l') (Expr.pi A B) (Expr.pi A' B')
  | ⟨_, hΓ, _, _, hA, hA'⟩, ⟨_, hΓ', _, _, hB, hB'⟩ => by
    obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
    part_unique
    have h1 := (I.ofType_ofTerm_synthLvl _).1 hA
    have h1' := (I.ofType_ofTerm_synthLvl _).1 hA'
    have h2 := (I.ofType_ofTerm_synthLvl _).1 hB
    have h2' := (I.ofType_ofTerm_synthLvl _).1 hB'
    simp only [UHomSeq.CObj.lvls_snoc] at h2 h2'
    exact ⟨_, hΓ, by omega, _,
      I.mem_ofType_pi.2 ⟨l, l', h1, h2, rfl, _, hA, _, hB, rfl⟩,
      I.mem_ofType_pi.2 ⟨l, l', h1', h2', rfl, _, hA', _, hB', rfl⟩⟩

theorem EqTpIH.sigma {Γ A A' B B' l l'} :
    I.EqTpIH Γ l A A' → I.EqTpIH ((A, l) :: Γ) l' B B' →
    I.EqTpIH Γ (max l l') (Expr.sigma A B) (Expr.sigma A' B')
  | ⟨_, hΓ, _, _, hA, hA'⟩, ⟨_, hΓ', _, _, hB, hB'⟩ => by
    obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
    part_unique
    have h1 := (I.ofType_ofTerm_synthLvl _).1 hA
    have h1' := (I.ofType_ofTerm_synthLvl _).1 hA'
    have h2 := (I.ofType_ofTerm_synthLvl _).1 hB
    have h2' := (I.ofType_ofTerm_synthLvl _).1 hB'
    simp only [UHomSeq.CObj.lvls_snoc] at h2 h2'
    exact ⟨_, hΓ, by omega, _,
      I.mem_ofType_sigma.2 ⟨l, l', h1, h2, rfl, _, hA, _, hB, rfl⟩,
      I.mem_ofType_sigma.2 ⟨l, l', h1', h2', rfl, _, hA', _, hB', rfl⟩⟩

theorem EqTpIH.Id {Γ A A' t t' u u' l} :
    I.EqTpIH Γ l A A' → I.EqTmIH Γ l A t t' → I.EqTmIH Γ l A u u' →
    I.EqTpIH Γ l (Expr.Id A t u) (Expr.Id A' t' u')
  | ⟨_, hΓ, _, _, hA, hA'⟩,
    ⟨_, hΓ₁, _, _, hA₁, _, ht, ht', ttp⟩,
    ⟨_, hΓ₂, _, _, hA₂, _, hu, hu', utp⟩ => by
    part_unique
    exact ⟨_, hΓ, ‹_›, _,
      I.mem_ofType_Id.2 ⟨_, hA, _, ht, _, hu, ttp, utp, rfl⟩,
      I.mem_ofType_Id.2 ⟨_, hA', _, ht', _, hu', ttp, utp, rfl⟩⟩

theorem EqTpIH.el {Γ A A' l} : I.EqTmIH Γ (l + 1) (Expr.univ l) A A' → I.EqTpIH Γ l A.el A'.el
  | ⟨_, hΓ, _, _, hA, _, ht, ht', ttp⟩ => by
    obtain ⟨_, eq⟩ := I.mem_ofType_univ.1 hA
    simp at eq; subst eq
    exact ⟨_, ‹_›, _, _,
      I.mem_ofType_el.2 ⟨_, _, ht, ttp, rfl⟩,
      I.mem_ofType_el.2 ⟨_, _, ht', ttp, rfl⟩⟩

theorem EqTpIH.el_code {E : Axioms χ} (slen : E.uMax ≤ s.length) {Γ A l} (_ : l < E.uMax) :
    I.WfTpIH Γ l A → I.EqTpIH Γ l A.code.el A
  | ⟨_, hΓ', _, _, hA⟩ =>
    ⟨_, ‹_›, ‹_›, _,
      I.mem_ofType_el.2 ⟨by omega, _,
        I.mem_ofTerm_code.2 ⟨_, rfl, _, hA, by simp; rfl⟩, s.code_tp .., rfl⟩,
      by rwa [s.el_code]⟩

theorem EqTpIH.trans {Γ A A' A'' l} : I.EqTpIH Γ l A A' → I.EqTpIH Γ l A' A'' → I.EqTpIH Γ l A A''
  | ⟨_, hΓ, hl, _, hA, hA'⟩, ⟨_, hΓ₁, _, _, hA'₁, hA''⟩ => by
    part_unique
    exact ⟨_, hΓ, hl, _, hA, hA''⟩

theorem WfTmIH.bvar {Γ A i l} (H : Lookup Γ i A l) : I.WfCtxIH Γ → I.WfTmIH Γ l A (Expr.bvar i)
  | ⟨_, hΓ⟩ =>
    have ⟨llen, _, h1, h2⟩ := I.var_sound H hΓ
    ⟨_, ‹_›, llen, _, h2, _, h1, rfl⟩

theorem EqTmIH.lam {Γ A A' B t t' l l'} :
    I.EqTpIH Γ l A A' → I.EqTmIH ((A, l) :: Γ) l' B t t' →
    I.EqTmIH Γ (max l l') (Expr.pi A B) (Expr.lam A t) (Expr.lam A' t')
  | ⟨_, hΓ, _, _, hA, hA'⟩, ⟨_, hΓ', _, _, hB, _, ht, ht', ttp⟩ => by
    obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
    part_unique
    have h1 := (I.ofType_ofTerm_synthLvl _).1 hA
    have h1' := (I.ofType_ofTerm_synthLvl _).1 hA'
    have hB1 := (I.ofType_ofTerm_synthLvl _).1 hB
    have h2 := (I.ofType_ofTerm_synthLvl _).2 ht
    have h2' := (I.ofType_ofTerm_synthLvl _).2 ht'
    simp only [UHomSeq.CObj.lvls_snoc] at hB1 h2 h2'
    refine ⟨_, hΓ, by omega, ?_⟩
    refine ⟨_, I.mem_ofType_pi.2 ⟨l, l', h1, hB1, rfl, _, hA, _, hB, rfl⟩, ?_⟩
    refine ⟨_, I.mem_ofTerm_lam.2 ⟨l, l', h1, h2, rfl, _, hA, _, ht, rfl⟩, ?_⟩
    refine ⟨I.mem_ofTerm_lam.2 ⟨l, l', h1', h2', rfl, _, hA', _, ht', rfl⟩, ?_⟩
    rw [lam_tp, ttp]

theorem EqTmIH.app {Γ A B B' f f' a a' l l'} :
    I.EqTpIH ((A, l) :: Γ) l' B B' →
    I.EqTmIH Γ (max l l') (Expr.pi A B) f f' → I.EqTmIH Γ l A a a' →
    I.EqTmIH Γ l' (Expr.subst a.toSb B) (Expr.app B f a) (Expr.app B' f' a')
  | ⟨_, hΓ', _, _, hB, hB'⟩, ⟨_, hΓ, _, _, hF, _, hf, hf', ftp⟩,
    ⟨_, hΓ₁, _, _, hA, _, ha, ha', atp⟩ => by
    obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
    part_unique
    have h1 := (I.ofType_ofTerm_synthLvl _).2 ha
    have h1' := (I.ofType_ofTerm_synthLvl _).2 ha'
    have hA1 := (I.ofType_ofTerm_synthLvl _).1 hA
    refine ⟨_, hΓ, _, _, I.mem_ofType_toSb _ ha _ hB, _,
      I.mem_ofTerm_app.2 ⟨l, h1, _, _, hf, _, ha, _, atp, _, hB, ?a, rfl⟩,
      I.mem_ofTerm_app.2 ⟨l, h1', _, _, hf', _, ha', _, atp, _, hB', ?a, rfl⟩,
      app_tp ..⟩
    obtain ⟨i₀, j₀, hi₀, hj₀, _, _, hA₁, _, hB₁, eq⟩ := I.mem_ofType_pi.1 hF
    have : i₀ = l := hi₀.trans hA1.symm; subst this
    have hB1 := (I.ofType_ofTerm_synthLvl _).1 hB
    simp only [UHomSeq.CObj.lvls_snoc] at hB1
    rw [hi₀, ← hA1] at hj₀
    have : j₀ = l' := hj₀.trans hB1.symm
    subst this
    part_unique
    rwa [ftp]

theorem EqTmIH.pair {Γ A B B' t t' u u' l l'} :
    I.EqTpIH ((A, l) :: Γ) l' B B' →
    I.EqTmIH Γ l A t t' → I.EqTmIH Γ l' (Expr.subst t.toSb B) u u' →
    I.EqTmIH Γ (max l l') (Expr.sigma A B) (Expr.pair B t u) (Expr.pair B' t' u')
  | ⟨_, hΓ', _, _, hB, hB'⟩, ⟨_, hΓ, _, _, hA, _, ht, ht', ttp⟩,
    ⟨_, hΓ₁, _, _, hBt, _, hu, hu', utp⟩ => by
    obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
    part_unique
    have hA1 := (I.ofType_ofTerm_synthLvl _).1 hA
    have hB1 := (I.ofType_ofTerm_synthLvl _).1 hB
    have h1 := (I.ofType_ofTerm_synthLvl _).2 ht
    have h1' := (I.ofType_ofTerm_synthLvl _).2 ht'
    have h2 := (I.ofType_ofTerm_synthLvl _).2 hu
    have h2' := (I.ofType_ofTerm_synthLvl _).2 hu'
    simp only [UHomSeq.CObj.lvls_snoc] at hB1
    refine ⟨_, hΓ, by omega, _,
      I.mem_ofType_sigma.2 ⟨l, l', hA1, hB1, rfl, _, hA, _, hB, by simp; rfl⟩,
      _,
      I.mem_ofTerm_pair.2 ⟨l, l', h1, h2, rfl, _, ht, _, ttp, _, hB, _, hu, ?a, by simp; rfl⟩,
      I.mem_ofTerm_pair.2 ⟨l, l', h1', h2', rfl, _, ht', _, ttp, _, hB', _, hu', ?a, by simp⟩,
      pair_tp ..⟩
    exact utp ▸ Part.mem_unique hBt (I.mem_ofType_toSb _ ht _ hB)

theorem EqTmIH.fst_snd {Γ A A' B B' p p' l l'} :
    I.EqTpIH Γ l A A' → I.EqTpIH ((A, l) :: Γ) l' B B' →
    I.EqTmIH Γ (max l l') (Expr.sigma A B) p p' →
    I.EqTmIH Γ l A (Expr.fst A B p) (Expr.fst A' B' p') ∧
    I.EqTmIH Γ l' (Expr.subst (Expr.fst A B p).toSb B)
      (Expr.snd A B p) (Expr.snd A' B' p')
  | ⟨_, hΓ, _, _, hA, hA'⟩, ⟨_, hΓ', _, _, hB, hB'⟩,
    ⟨_, hΓ₁, _, _, hP, _, hp, hp', ptp⟩ => by
    obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
    part_unique
    have hA1 := (I.ofType_ofTerm_synthLvl _).1 hA
    have hA1' := (I.ofType_ofTerm_synthLvl _).1 hA'
    have hB1 := (I.ofType_ofTerm_synthLvl _).1 hB
    have hB1' := (I.ofType_ofTerm_synthLvl _).1 hB'
    simp only [UHomSeq.CObj.lvls_snoc] at hB1 hB1'
    have hf := I.mem_ofTerm_fst.2 ⟨l', hB1, _, _, hA, _, hB, _, hp, ?a, rfl⟩
    have hf' := I.mem_ofTerm_fst.2 ⟨l', hB1', _, _, hA', _, hB', _, hp', ?a, rfl⟩
    refine ⟨
      ⟨_, hΓ, _, _, hA, _, hf, hf', fst_tp ..⟩,
      ⟨_, hΓ, _, _, I.mem_ofType_toSb _ hf _ hB, _,
        I.mem_ofTerm_snd.2 ⟨l, hA1, _, _, hA, _, hB, _, hp, ?a, rfl⟩,
        I.mem_ofTerm_snd.2 ⟨l, hA1', _, _, hA', _, hB', _, hp', ?a, rfl⟩,
        snd_tp ..⟩⟩
    obtain ⟨i₀, j₀, hi₀, hj₀, _, _, hA₁, _, hB₁, eq⟩ := I.mem_ofType_sigma.1 hP
    have : i₀ = l := hi₀.trans hA1.symm; subst this
    rw [hi₀, ← hA1] at hj₀
    have : j₀ = l' := hj₀.trans hB1.symm; subst this
    part_unique
    rwa [ptp]

theorem EqTmIH.refl_tm {Γ A t t' l} :
    I.EqTmIH Γ l A t t' → I.EqTmIH Γ l (Expr.Id A t t) (Expr.refl t) (Expr.refl t')
  | ⟨_, hΓ, _, _, hA, _, ht, ht', ttp⟩ => by
    refine ⟨_, hΓ, _, _,
      I.mem_ofType_Id.2 ⟨_, hA, _, ht, _, ht, ttp, ttp, rfl⟩, _,
      I.mem_ofTerm_refl.2 ⟨_, ht, rfl⟩,
      I.mem_ofTerm_refl.2 ⟨_, ht', rfl⟩,
      ?_⟩
    simp; congr

theorem EqTmIH.idRec {Γ A M M' t t' r r' u u' h h' l l'} :
    I.EqTmIH Γ l A t t' →
    I.EqTpIH ((.Id (.subst .wk A) (.subst .wk t) (.bvar 0), l) :: (A, l) :: Γ) l' M M' →
    I.EqTmIH Γ l' (.subst (.snoc t.toSb (.refl t)) M) r r' →
    I.EqTmIH Γ l A u u' →
    I.EqTmIH Γ l (.Id A t u) h h' →
    I.EqTmIH Γ l' (.subst (.snoc u.toSb h) M)
      (.idRec t M r u h) (.idRec t' M' r' u' h') := by
  intro ⟨_, hΓ, _, _, hA, _, ht, ht', ttp⟩ ⟨_, hΓ', _, _, hM, hM'⟩
      ⟨_, hΓ₁, _, _, hR, _, hr, hr', rtp⟩ ⟨_, hΓ₂, _, _, hA₁, _, hu, hu', utp⟩
      ⟨_, hΓ₃, _, _, hH, _, hh, hh', htp⟩
  part_unique
  cases I.ofCtx_id_bvar hΓ hA ht ttp hΓ'
  obtain ⟨_, hA₁, _, ht₁, _, hu₁, _, _, rfl⟩ := I.mem_ofType_Id.1 hH
  part_unique
  cases ttp
  have h1 := (I.ofType_ofTerm_synthLvl _).2 ht
  have h1' := (I.ofType_ofTerm_synthLvl _).2 ht'
  have hR' := I.mem_ofType_snoc_toSb _ _ ht rfl (I.mem_ofTerm_refl.2 ⟨_, ht, rfl⟩)
    (by simp [PolymorphicIdIntro.weakenId, ← Id_comp]) hM
  have rtp' : _ := rtp ▸ Part.mem_unique hR hR'
  refine ⟨_, hΓ, _, _,
    I.mem_ofType_snoc_toSb _ _ hu utp hh
      (by rw [htp]; simp [PolymorphicIdIntro.weakenId, ← Id_comp]) hM, _,
    I.mem_ofTerm_idRec.2 ⟨l, h1, _, _, ht, _, rfl, _, rfl, _, hM, _, hr, rtp', _, hu, utp,
      _, hh, htp, rfl⟩,
    I.mem_ofTerm_idRec.2 ⟨l, h1', _, _, ht', _, rfl, _, rfl, _, hM', _, hr', rtp', _, hu', utp,
      _, hh', htp, rfl⟩,
    idRec_tp (I_eq := rfl) ..⟩

theorem EqTmIH.code {E : Axioms χ} (slen : E.uMax ≤ s.length) {Γ A A' l} (_ : l < E.uMax) :
    I.EqTpIH Γ l A A' → I.EqTmIH Γ (l + 1) (Expr.univ l) A.code A'.code
  | ⟨_, hΓ, _, _, hA, hA'⟩ =>
    ⟨_, hΓ, by omega, _,
      I.mem_ofType_univ.2 ⟨rfl, by simp⟩, _,
      I.mem_ofTerm_code.2 ⟨_, rfl, _, hA, by simp; rfl⟩,
      I.mem_ofTerm_code.2 ⟨_, rfl, _, hA', by simp⟩,
      s.code_tp ..⟩

theorem EqTmIH.app_lam {Γ A B t u l l'} :
    I.WfTmIH ((A, l) :: Γ) l' B t → I.WfTmIH Γ l A u →
    I.EqTmIH Γ l' (Expr.subst u.toSb B) (Expr.app B (Expr.lam A t) u)
      (Expr.subst u.toSb t)
  | ⟨_, hΓ', _, _, hB, _, ht, ttp⟩, ⟨_, hΓ, _, _, hA, _, hu, utp⟩ => by
    obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
    part_unique
    have hA1 := (I.ofType_ofTerm_synthLvl _).1 hA
    have h1 := (I.ofType_ofTerm_synthLvl _).2 ht
    have hu1 := (I.ofType_ofTerm_synthLvl _).2 hu
    simp only [UHomSeq.CObj.lvls_snoc] at h1
    refine ⟨_, hΓ, by omega, ?_⟩
    refine ⟨_, I.mem_ofType_toSb _ hu utp hB, ?_⟩
    refine ⟨_, I.mem_ofTerm_app.2 ⟨l, hu1, _, _,
        I.mem_ofTerm_lam.2 ⟨l, l', hA1, h1, rfl, _, hA, _, ht, by simp [ttp]⟩,
        _, hu, _, utp, _, hB, lam_tp (b_tp := ttp) ..,
        (PolymorphicPi.app_lam (t_tp := ttp) ..).symm⟩,
        ?_⟩
    exact ⟨I.mem_ofTerm_toSb _ hu _ ht, by simp [ttp]⟩

theorem EqTmIH.fst_snd_pair {Γ A B t u l l'} :
    I.WfTpIH ((A, l) :: Γ) l' B → I.WfTmIH Γ l A t → I.WfTmIH Γ l' (Expr.subst t.toSb B) u →
    I.EqTmIH Γ l A (Expr.fst A B (Expr.pair B t u)) t ∧
    I.EqTmIH Γ l' (Expr.subst t.toSb B) (Expr.snd A B (Expr.pair B t u)) u
  | ⟨_, hΓ', _, _, hB⟩, ⟨_, hΓ, _, _, hA, _, ht, ttp⟩, ⟨_, hΓ₁, _, _, hU, _, hu, utp⟩ => by
    obtain ⟨_, hΓ₁, _, _, hA₁, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ'
    part_unique
    have := I.mem_ofType_toSb _ ht ttp hB
    part_unique
    have hA1 := (I.ofType_ofTerm_synthLvl _).1 hA
    have hB1 := (I.ofType_ofTerm_synthLvl _).1 hB
    have h1 := (I.ofType_ofTerm_synthLvl _).2 ht
    have h2 := (I.ofType_ofTerm_synthLvl _).2 hu
    simp only [UHomSeq.CObj.lvls_snoc] at hB1
    refine
      have hp := I.mem_ofTerm_pair.2 ⟨l, l', h1, h2, rfl, _, ht, _, ttp, _, hB, _, hu, utp, by simp⟩
      have tp := pair_tp (b_tp := utp) ..
      ⟨⟨_, hΓ, _, _, hA, _,
        I.mem_ofTerm_fst.2 ⟨l', hB1, _, _, hA, _, hB, _, hp, tp, (fst_pair ..).symm⟩,
        ht, ttp⟩,
       ⟨_, hΓ, _, _, I.mem_ofType_toSb _ ht ttp hB, _,
        I.mem_ofTerm_snd.2 ⟨l, hA1, _, _, hA, _, hB, _, hp, tp, (snd_pair ..).symm⟩,
        hu, utp⟩⟩

theorem EqTmIH.idRec_refl {Γ A M t r l l'} :
    I.WfTmIH Γ l A t →
    I.WfTpIH ((.Id (.subst .wk A) (.subst .wk t) (.bvar 0), l) :: (A, l) :: Γ) l' M →
    I.WfTmIH Γ l' (.subst (.snoc t.toSb (.refl t)) M) r →
    I.EqTmIH Γ l' (.subst (.snoc t.toSb (.refl t)) M)
      (.idRec t M r t (.refl t)) r := by
  intro ⟨_, hΓ, _, _, hA, _, ht, ttp⟩ ⟨_, hΓ', _, _, hM⟩ ⟨_, hΓ₁, _, _, hR, _, hr, rtp⟩
  part_unique
  cases I.ofCtx_id_bvar hΓ hA ht ttp hΓ'
  cases ttp
  have ht1 := (I.ofType_ofTerm_synthLvl _).2 ht
  have h1 := I.mem_ofTerm_refl.2 ⟨_, ht, rfl⟩
  have sM := I.mem_ofType_snoc_toSb _ _ ht rfl h1
    (by simp [PolymorphicIdIntro.weakenId, ← Id_comp]) hM
  have sr := rtp ▸ Part.mem_unique hR sM
  refine ⟨_, hΓ, _, _, sM, _,
    I.mem_ofTerm_idRec.2 ⟨l, ht1, _, _, ht, _, rfl, _, rfl, _, hM, _, hr, by simp [sr],
      _, ht, rfl, _, h1, by simp, ?_⟩,
    hr, sr⟩
  exact ((s.idElim l l' _ _).idRec_refl _ rfl _ rfl _ _ _).symm

theorem EqTmIH.lam_app {Γ A B f l l'} :
    I.WfTpIH Γ l A → I.WfTpIH ((A, l) :: Γ) l' B →
    I.WfTmIH Γ (max l l') (.pi A B) f →
    I.EqTmIH Γ (max l l') (.pi A B) f
      (.lam A (.app (.subst (.up .wk) B) (.subst .wk f) (.bvar 0)))
  | ⟨_, hΓ₁, _, sA₀, hA₀⟩, ⟨_, hΓ₂, _, sB₀, hB₀⟩, ⟨_, hΓ, _, _, hF, _, hf, ftp⟩ => by
    obtain ⟨_, hΓ₃, _, _, hA₃, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ₂
    part_unique
    have hA1 := (I.ofType_ofTerm_synthLvl _).1 hA₀
    have hB1 := (I.ofType_ofTerm_synthLvl _).1 hB₀
    simp only [UHomSeq.CObj.lvls_snoc] at hB1
    have hF' : _ ∈ I.ofType _ (max l l') (.pi A B) :=
      I.mem_ofType_pi.2 ⟨l, l', hA1, hB1, rfl, _, hA₀, _, hB₀, rfl⟩
    part_unique
    refine ⟨_, hΓ, by omega, _, hF, _, hf, ?_, ftp⟩
    have sB' := I.mem_ofType_up _ hB₀
    have hv : s[l].var sA₀ ∈ _ := CObj.mem_var_zero.2 ⟨rfl, rfl⟩
    have happ : _ ∈ I.ofTerm _ l'
        (Expr.app (.subst (.up .wk) B) (.subst .wk f) (.bvar 0)) :=
      I.mem_ofTerm_app.2 ⟨l, rfl, _, _, I.mem_ofTerm_wk _ hf, s[l].var sA₀, hv, _, by simp,
        _, sB', by simp only [Category.assoc, ftp, ← Pi_comp], rfl⟩
    have hlam_lvl := (I.ofType_ofTerm_synthLvl _).2 happ
    simp only [UHomSeq.CObj.lvls_snoc] at hlam_lvl
    refine I.mem_ofTerm_lam.2 ⟨l, l', hA1, hlam_lvl, rfl, _, hA₀, _, happ, ?_⟩
    dsimp
    conv_lhs => rw [← (s.polyPi l l' _ _).etaExpand_eq _ _ ftp, etaExpand]
    congr 1
    simp only [app_tp, ← Category.assoc]
    conv_lhs => rw [← Category.id_comp sB₀]
    congr 1
    apply (s[l].disp_pullback _).hom_ext <;> simp

theorem EqTmIH.pair_fst_snd {Γ A B p l l'} :
    I.WfTpIH Γ l A → I.WfTpIH ((A, l) :: Γ) l' B →
    I.WfTmIH Γ (max l l') (Expr.sigma A B) p →
    I.EqTmIH Γ (max l l') (Expr.sigma A B) p
      (Expr.pair B (Expr.fst A B p) (Expr.snd A B p))
  | ⟨_, hΓ₁, _, _, hA₀⟩, ⟨_, hΓ₂, _, _, hB₀⟩, ⟨_, hΓ, _, _, hP, _, hp, ptp⟩ => by
    obtain ⟨_, hΓ₃, _, _, hA₃, rfl⟩ := I.mem_ofCtx_snoc.1 hΓ₂
    part_unique
    have hA1 := (I.ofType_ofTerm_synthLvl _).1 hA₀
    have hB1 := (I.ofType_ofTerm_synthLvl _).1 hB₀
    simp only [UHomSeq.CObj.lvls_snoc] at hB1
    have hP' : _ ∈ I.ofType _ (max l l') (.sigma A B) :=
      I.mem_ofType_sigma.2 ⟨l, l', hA1, hB1, rfl, _, hA₀, _, hB₀, rfl⟩
    part_unique
    have h1 : _ ∈ I.ofTerm _ l (Expr.fst A B p) :=
      I.mem_ofTerm_fst.2 ⟨l', hB1, by omega, _, hA₀, _, hB₀, _, hp, ptp, rfl⟩
    have h2 : _ ∈ I.ofTerm _ l' (Expr.snd A B p) :=
      I.mem_ofTerm_snd.2 ⟨l, hA1, by omega, _, hA₀, _, hB₀, _, hp, ptp, rfl⟩
    have h1l := (I.ofType_ofTerm_synthLvl _).2 h1
    have h2l := (I.ofType_ofTerm_synthLvl _).2 h2
    exact ⟨_, hΓ, _, _, hP, _, hp,
      I.mem_ofTerm_pair.2 ⟨l, l', h1l, h2l, rfl, _, h1, _, fst_tp .., _, hB₀,
        _, h2, snd_tp .., by simp⟩,
      ptp⟩

theorem EqTmIH.code_el {Γ a l} :
    I.WfTmIH Γ (l + 1) (Expr.univ l) a → I.EqTmIH Γ (l + 1) (Expr.univ l) a a.el.code
  | ⟨_, hΓ, _, _, hA, _, ha, atp⟩ => by
    obtain ⟨_, eq⟩ := I.mem_ofType_univ.1 hA; simp at eq; subst eq
    exact
      have h1 := I.mem_ofType_el.2 ⟨_, _, ha, atp, rfl⟩
      ⟨_, hΓ, by omega, _, hA, _, ha, I.mem_ofTerm_code.2 ⟨_, rfl, _, h1, by simp⟩, atp⟩

theorem EqTmIH.conv {Γ A A' t t' l} : I.EqTmIH Γ l A t t' → I.EqTpIH Γ l A A' → I.EqTmIH Γ l A' t t'
  | ⟨_, hΓ, _, _, hA, ht⟩, ⟨_, hΓ₁, _, _, hA₁, hA'⟩ => by
    part_unique
    exact ⟨_, hΓ, _, _, hA', ht⟩

theorem EqTmIH.trans {Γ A t t' t'' l} :
    I.EqTmIH Γ l A t t' → I.EqTmIH Γ l A t' t'' → I.EqTmIH Γ l A t t''
  | ⟨_, hΓ, hl, _, hA, _, ht, ht', ttp⟩, ⟨_, hΓ₁, _, _, _, _, ht'₁, ht'', _⟩ => by
    part_unique
    exact ⟨_, hΓ, hl, _, hA, _, ht, ht'', ttp⟩

/-- `I` is a well-formed interpretation of the axiom environment `E`. -/
structure Wf (I : Interpretation χ s) (E : Axioms χ) (slen : E.uMax ≤ s.length) : Prop where
  ax {c Al} (Ec : E c = some Al) :
    ∃ (hle : Al.1.2 ≤ E.uMax), ∃ sc, I.ax c Al.1.2 = some sc ∧
    ∃ sA : (𝟭_ 𝒞) ⟶ s[Al.1.2].Ty,
      sA ∈ I.ofType s.nilCObj Al.1.2 Al.1.1 ∧
      sc ≫ s[Al.1.2].tp = sA

section
variable {E : Axioms χ} {slen : E.uMax ≤ s.length} [Iwf : Fact (I.Wf E slen)]
include Iwf

theorem WfTmIH.ax {Γ c Al} (Ec : E c = some Al) :
    I.WfCtxIH Γ → I.WfTmIH Γ Al.val.2 Al.val.1 (Expr.ax c Al.val.1)
  | ⟨Γ, hΓ⟩ => by
    have ⟨hle, _, eq, _, sA, sA_tp⟩ := Iwf.out.ax Ec
    have hl := (I.ofType_ofTerm_synthLvl _).1 sA
    have := I.mem_ofType_of_isClosed Al.2 Γ (by omega) sA
    exact ⟨_, hΓ, by omega, _, this, _, I.mem_ofTerm_ax.2 ⟨Al.2, hl, _, eq, rfl⟩,
      by simp [sA_tp]⟩

theorem ofType_ofTerm_sound :
    (∀ {Γ}, WfCtx E Γ → I.WfCtxIH Γ) ∧
    (∀ {Γ l A}, (Awf : E ∣ Γ ⊢[l] A) → I.WfTpIH Γ l A) ∧
    (∀ {Γ l A B}, (Aeq : E ∣ Γ ⊢[l] A ≡ B) → I.EqTpIH Γ l A B) ∧
    (∀ {Γ l A t}, (twf : E ∣ Γ ⊢[l] t : A) → I.WfTmIH Γ l A t) ∧
    (∀ {Γ l A t u}, (teq : E ∣ Γ ⊢[l] t ≡ u : A) → I.EqTmIH Γ l A t u) := by
  mutual_induction WfCtx

  case nil => exact .nil
  case snoc => exact fun _ _ _ => .snoc

  case pi' => exact fun _ _ h1 h2 => (h1.refl.pi h2.refl).left
  case sigma' => exact fun _ _ h1 h2 => (h1.refl.sigma h2.refl).left
  case Id' => exact fun _ _ _ h1 h2 h3 => (h1.refl.Id h2.refl h3.refl).left
  case univ => exact fun _ => .univ slen
  case el => exact fun _ h1 => (EqTpIH.el h1.refl).left

  case cong_pi' => exact fun _ _ _ _ _ _ => .pi
  case cong_sigma' => exact fun _ _ _ _ _ _ => .sigma
  case cong_Id => exact fun _ _ _ => .Id
  case cong_el => exact fun _ => .el
  case el_code => exact fun h _ => .el_code slen h
  case refl_tp => exact fun _ h => h.refl
  case symm_tp => exact fun _ => .symm
  case trans_tp => exact fun _ _ => .trans

  case ax => exact fun _ Ec _ h _ => .ax Ec h
  case bvar => exact fun _ => .bvar
  case lam' => exact fun _ _ h1 h2 => (h2.refl.lam h1.refl).left
  case app' => exact fun _ _ _ _ _ h1 h2 h3 => (h2.refl.app h1.refl h3.refl).left
  case pair' => exact fun _ _ _ _ _ h1 h2 h3 => (h2.refl.pair h1.refl h3.refl).left
  case fst' => exact fun _ _ _ h1 h2 h3 => (h3.refl.fst_snd h1.refl h2.refl).1.left
  case snd' => exact fun _ _ _ h1 h2 h3 => (h3.refl.fst_snd h1.refl h2.refl).2.left
  case refl' => exact fun _ _ _ h1 => h1.refl.refl_tm.left
  case idRec' => exact fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 =>
    (h1.refl.idRec h2.refl h3.refl h4.refl h5.refl).left
  case code => exact fun h _ h1 => (EqTmIH.code slen h h1.refl).left
  case conv => exact fun _ _ h1 h2 => (h1.refl.conv h2).left

  case cong_lam' => exact fun _ _ _ _ _ _ => .lam
  case cong_app' => exact fun _ _ _ _ _ => .app
  case cong_fst' => exact fun _ _ _ _ _ h1 h2 h3 => (h3.fst_snd h1 h2).1
  case cong_snd' => exact fun _ _ _ _ _ h1 h2 h3 => (h3.fst_snd h1 h2).2
  case cong_idRec' => exact fun _ _ _ _ _ _ _ _ _ => .idRec
  case cong_code => exact fun h _ => .code slen h
  case app_lam' => exact fun _ _ _ _ _ _ => .app_lam
  case fst_pair' => exact fun _ _ _ _ _ h1 h2 h3 => (EqTmIH.fst_snd_pair h1 h2 h3).1
  case snd_pair' => exact fun _ _ _ _ _ h1 h2 h3 => (EqTmIH.fst_snd_pair h1 h2 h3).2
  case idRec_refl' => exact fun _ _ _ _ _ => .idRec_refl
  case lam_app' => exact fun _ _ _ => .lam_app
  case pair_fst_snd' => exact fun _ _ _ => .pair_fst_snd
  case code_el => exact fun _ => .code_el
  case conv_eq => exact fun _ _ => .conv
  case refl_tm => exact fun _ h => h.refl
  case symm_tm' => exact fun _ _ _ => .symm
  case trans_tm' => exact fun _ _ _ _ => .trans

/-! ## Interpretation API -/

variable {Γ : Ctx χ} {A B t u : Expr χ} {l : Nat}

/-- Given `Γ` s.t. `WfCtx Γ`, return `⟦Γ⟧`. -/
def interpCtx (H : WfCtx E Γ) : s.CObj :=
  (I.ofCtx Γ).get <| Part.dom_iff_mem.mpr (I.ofType_ofTerm_sound.1 H)

@[simp] theorem interpCtx_mem (H : WfCtx E Γ) : I.interpCtx H ∈ I.ofCtx Γ :=
  Part.get_mem ..

/-- Given `Γ, l, A` s.t. `Γ ⊢[l] A`, return `⟦A⟧_⟦Γ⟧`. -/
def interpTy (H : E ∣ Γ ⊢[l] A) : (I.interpCtx H.wf_ctx |>.1) ⟶ (s[l]'(H.lt_slen slen)).Ty :=
  (I.ofType _ l A (H.lt_slen slen)).get <| by
    have ⟨_, h1, _, h2⟩ := I.ofType_ofTerm_sound.2.1 H
    have := I.interpCtx_mem H.wf_ctx
    part_unique
    exact Part.dom_iff_mem.mpr h2

@[simp] theorem interpTy_mem (H : E ∣ Γ ⊢[l] A) : I.interpTy H ∈ I.ofType _ l A :=
  Part.get_mem ..

theorem interpTy_eq (H : E ∣ Γ ⊢[l] A ≡ B) :
    I.interpTy H.wf_left = I.interpTy H.wf_right := by
  have ⟨_, h1, _, _, ⟨_, eq⟩, _, rfl⟩ := I.ofType_ofTerm_sound.2.2.1 H
  unfold interpTy
  have := I.interpCtx_mem H.wf_ctx
  part_unique
  exact eq

/-- Given `Γ, l, t, A` s.t. `Γ ⊢[l] t : A`, return `⟦t⟧_⟦Γ⟧`. -/
def interpTm (H : E ∣ Γ ⊢[l] t : A) :
    (I.interpCtx H.wf_ctx |>.1) ⟶ (s[l]'(H.lt_slen slen)).Tm :=
  (I.ofTerm _ l t (H.lt_slen slen)).get <| by
    have ⟨_, h1, _, _, _, _, ⟨h2, rfl⟩, _⟩ := I.ofType_ofTerm_sound.2.2.2.1 H
    have := I.interpCtx_mem H.wf_ctx
    part_unique
    exact h2

@[simp] theorem interpTm_mem (H : E ∣ Γ ⊢[l] t : A) : I.interpTm H ∈ I.ofTerm _ l t :=
  Part.get_mem ..

@[simp] theorem interpTm_tp (H : E ∣ Γ ⊢[l] t : A) :
    I.interpTm H ≫ (s[l]'(H.lt_slen slen)).tp = I.interpTy H.wf_tp := by
  have ⟨_, h1, _, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, h2⟩ := I.ofType_ofTerm_sound.2.2.2.1 H
  have := I.interpCtx_mem H.wf_ctx
  part_unique
  exact h2

theorem interpTm_eq (H : E ∣ Γ ⊢[l] t ≡ u : A) :
    I.interpTm H.wf_left = I.interpTm H.wf_right := by
  have ⟨_, h1, _, _, _, _, ⟨_, h2⟩, ⟨_, rfl⟩, _⟩ := I.ofType_ofTerm_sound.2.2.2.2 H
  have := I.interpCtx_mem H.wf_ctx
  part_unique
  exact h2

end

def empty (χ : Type*) (s : UHomSeq 𝒞) : Interpretation χ s where
  ax _ _ _ := none

def snoc [DecidableEq χ] (I : Interpretation χ s) (c : χ) (l : Nat) (l_lt : l < s.length)
    (sc : (𝟭_ 𝒞) ⟶ s[l].Tm) :
    Interpretation χ s where
  ax d k _ := if h : c = d ∧ k = l then some (h.2 ▸ sc) else I.ax d k

end Interpretation
end UnstructuredUniverse
