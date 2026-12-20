import HoTTLean.Syntax.Autosubst

/-! ## Typing rules

In this file we specify typing judgments of the type theory
as `Prop`-valued relations. -/

namespace SynthLean

declare_syntax_cat judgment
scoped syntax:50 term:51 : judgment
scoped syntax:50 term:51 " ≡ " term:51 : judgment
scoped syntax:50 term:51 " : " term:51 : judgment
scoped syntax:50 term:51 " ≡ " term:51 " : " term:51 : judgment

/-- An *axiom environment* is a universe bound `uMax` together with a
(possibly infinite) set of closed term constants indexed by a type of names `χ`.
`χ` is in general larger than necessary
and not all names correspond to constants.
We record the universe level and type of each constant.

We do not support type constants directly:
they are just term constants in a universe.
This does mean we cannot have type constants at level `uMax`.

We do *not* use `Axioms` for definitions;
the native Lean `Environment` is used instead. -/
structure Axioms (χ : Type*) where
  /-- The universe bound `M` such that `l < M` is required for universe rules. -/
  uMax : Nat
  /-- Mapping from constant names to their closed type and universe level. -/
  map : χ → Option { Al : Expr χ × Nat // Al.1.isClosed }

instance {χ : Type*} : CoeFun (Axioms χ)
    (fun _ => χ → Option { Al : Expr χ × Nat // Al.1.isClosed }) where
  coe := Axioms.map

/-- A typing context consisting of type expressions and their universe levels. -/
abbrev Ctx (χ : Type*) := List (Expr χ × Nat)

variable {χ : Type*} (E : Axioms χ)

/-- `Lookup Γ i A l` means that `A = A'[↑ⁱ⁺¹]` where `Γ[i] = (A', l)`.
Together with `⊢ Γ`, this implies `Γ ⊢[l] .bvar i : A`. -/
inductive Lookup : Ctx χ → Nat → Expr χ → Nat → Prop where
  | zero (Γ A l) : Lookup ((A,l) :: Γ) 0 (A.subst Expr.wk) l
  | succ {Γ A i l} (Bk) : Lookup Γ i A l → Lookup (Bk :: Γ) (i+1) (A.subst Expr.wk) l

/-- Judgment syntax not parameterized by an environment.
Used locally to define typing rules without repeating `E ∣ Γ`. -/
local syntax:25 term:51 " ⊢[" term:51 "] " judgment:50 : term

set_option hygiene false in
macro_rules
  | `($Γ ⊢[$l:term] $A:term) => `(WfTp $Γ $l $A)
  | `($Γ ⊢[$l:term] $A:term ≡ $B:term) => `(EqTp $Γ $l $A $B)
  | `($Γ ⊢[$l:term] $t:term : $A:term) => `(WfTm $Γ $l $A $t)
  | `($Γ ⊢[$l:term] $t:term ≡ $u:term : $A:term) => `(EqTm $Γ $l $A $t $u)

mutual
/-- All types in the given context are well-formed. -/
inductive WfCtx : Ctx χ → Prop
  | nil : WfCtx []
  | snoc {Γ A l} :
    WfCtx Γ →
    Γ ⊢[l] A →
    WfCtx ((A,l) :: Γ)

/-- The type is well-formed at the specified universe level.

Many of the inference rules have redundant premises ("presuppositions");
these rules are postfixed with a prime (').
This makes it easier to push syntactic metatheory through.
After proving inversion lemmas,
we define more efficient rules with fewer premises,
named the same but without the prime.
This is not just for usability:
it also means the Lean kernel is checking smaller derivation trees.

Convention on order of implicit parameters:
contexts, types, terms, de Bruijn indices, universe levels. -/
inductive WfTp : Ctx χ → Nat → Expr χ → Prop
  -- Type formers
  | pi' {Γ A B l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[max l l'] .pi A B

  | sigma' {Γ A B l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[max l l'] .sigma A B

  | Id' {Γ A t u l} :
    Γ ⊢[l] A →
    Γ ⊢[l] t : A →
    Γ ⊢[l] u : A →
    Γ ⊢[l] .Id A t u

  | univ {Γ l} :
    WfCtx Γ →
    l < E.uMax →
    Γ ⊢[l+1] .univ l

  | el {Γ A l} :
    Γ ⊢[l+1] A : .univ l →
    Γ ⊢[l] .el A

/-- The two types are equal at the specified universe level. -/
inductive EqTp : Ctx χ → Nat → Expr χ → Expr χ → Prop
  -- Congruences
  | cong_pi' {Γ A A' B B' l l'} :
    Γ ⊢[l] A →
    Γ ⊢[l] A' →
    Γ ⊢[l] A ≡ A' →
    (A,l) :: Γ ⊢[l'] B ≡ B' →
    Γ ⊢[max l l'] .pi A B ≡ .pi A' B'

  | cong_sigma' {Γ A A' B B' l l'} :
    Γ ⊢[l] A →
    Γ ⊢[l] A' →
    Γ ⊢[l] A ≡ A' →
    (A,l) :: Γ ⊢[l'] B ≡ B' →
    Γ ⊢[max l l'] .sigma A B ≡ .sigma A' B'

  | cong_Id {Γ A A' t t' u u' l} :
    Γ ⊢[l] A ≡ A' →
    Γ ⊢[l] t ≡ t' : A →
    Γ ⊢[l] u ≡ u' : A →
    Γ ⊢[l] .Id A t u ≡ .Id A' t' u'

  | cong_el {Γ A A' l} :
    Γ ⊢[l+1] A ≡ A' : .univ l →
    Γ ⊢[l] .el A ≡ .el A'

  -- Reductions
  | el_code {Γ A l} :
    l < E.uMax →
    Γ ⊢[l] A →
    Γ ⊢[l] .el (.code A) ≡ A

  -- Reflexive-symmetric-transitive closure
  | refl_tp {Γ A l} :
    Γ ⊢[l] A →
    Γ ⊢[l] A ≡ A

  | symm_tp {Γ A A' l} :
    Γ ⊢[l] A ≡ A' →
    Γ ⊢[l] A' ≡ A

  | trans_tp {Γ A A' A'' l} :
    Γ ⊢[l] A ≡ A' →
    Γ ⊢[l] A' ≡ A'' →
    Γ ⊢[l] A ≡ A''

/-- The term has the specified type at the specified universe level.

Note: the type is the _first_ `Expr` argument. -/
inductive WfTm : Ctx χ → Nat → Expr χ → Expr χ → Prop
  -- Term formers
  | ax {Γ c Al} :
    WfCtx Γ →
    E c = some Al →
    Γ ⊢[Al.val.2] Al.val.1 →
    Γ ⊢[Al.val.2] .ax c Al.val.1 : Al.val.1

  | bvar {Γ A i l} :
    WfCtx Γ →
    Lookup Γ i A l →
    Γ ⊢[l] .bvar i : A

  | lam' {Γ A B t l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] t : B →
    Γ ⊢[max l l'] .lam A t : .pi A B

  | app' {Γ A B f a l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[max l l'] f : .pi A B →
    Γ ⊢[l] a : A →
    Γ ⊢[l'] .app B f a : B.subst a.toSb

  | pair' {Γ A B t u l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[l] t : A →
    Γ ⊢[l'] u : B.subst t.toSb →
    Γ ⊢[max l l'] .pair B t u : .sigma A B

  | fst' {Γ A B p l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[max l l'] p : .sigma A B →
    Γ ⊢[l] .fst A B p : A

  | snd' {Γ A B p l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[max l l'] p : .sigma A B →
    Γ ⊢[l'] .snd A B p : B.subst (Expr.fst A B p).toSb

  | refl' {Γ A t l} :
    Γ ⊢[l] A →
    Γ ⊢[l] t : A →
    Γ ⊢[l] .refl t : .Id A t t

  | idRec' {Γ A M t r u h l l'} :
    Γ ⊢[l] A →
    Γ ⊢[l] t : A →
    (.Id (A.subst Expr.wk) (t.subst Expr.wk) (.bvar 0), l) :: (A, l) :: Γ ⊢[l'] M →
    Γ ⊢[l'] r : M.subst (.snoc t.toSb <| .refl t) →
    Γ ⊢[l] u : A →
    Γ ⊢[l] h : .Id A t u →
    Γ ⊢[l'] .idRec t M r u h : M.subst (.snoc u.toSb h)

  | code {Γ A l} :
    l < E.uMax →
    Γ ⊢[l] A →
    Γ ⊢[l+1] .code A : .univ l

  -- Conversion
  | conv {Γ A A' t l} :
    Γ ⊢[l] t : A →
    Γ ⊢[l] A ≡ A' →
    Γ ⊢[l] t : A'

/-- The two terms are equal at the specified type and universe level.

Note: the type is the _first_ `Expr` argument in order to make `gcongr` work.
We still pretty-print it last following convention. -/
inductive EqTm : Ctx χ → Nat → Expr χ → Expr χ → Expr χ → Prop
  -- Congruences
  | cong_lam' {Γ A A' B t t' l l'} :
    Γ ⊢[l] A →
    Γ ⊢[l] A' →
    Γ ⊢[l] A ≡ A' →
    (A,l) :: Γ ⊢[l'] t ≡ t' : B →
    Γ ⊢[max l l'] .lam A t ≡ .lam A' t' : .pi A B

  | cong_app' {Γ A B B' f f' a a' l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B ≡ B' →
    Γ ⊢[max l l'] f ≡ f' : .pi A B →
    Γ ⊢[l] a ≡ a' : A →
    Γ ⊢[l'] .app B f a ≡ .app B' f' a' : B.subst a.toSb

  | cong_fst' {Γ A A' B B' p p' l l'} :
    Γ ⊢[l] A →
    Γ ⊢[l] A ≡ A' →
    (A,l) :: Γ ⊢[l'] B ≡ B' →
    Γ ⊢[max l l'] p ≡ p' : .sigma A B →
    Γ ⊢[l] .fst A B p ≡ .fst A' B' p' : A

  | cong_snd' {Γ A A' B B' p p' l l'} :
    Γ ⊢[l] A →
    Γ ⊢[l] A ≡ A' →
    (A,l) :: Γ ⊢[l'] B ≡ B' →
    Γ ⊢[max l l'] p ≡ p' : .sigma A B →
    Γ ⊢[l'] .snd A B p ≡ .snd A' B' p' : B.subst (Expr.fst A B p).toSb

  | cong_idRec' {Γ A M M' t t' r r' u u' h h' l l'} :
    Γ ⊢[l] A →
    Γ ⊢[l] t : A →
    Γ ⊢[l] t ≡ t' : A →
    (.Id (A.subst Expr.wk) (t.subst Expr.wk) (.bvar 0), l) :: (A, l) :: Γ ⊢[l'] M ≡ M' →
    Γ ⊢[l'] r ≡ r' : M.subst (.snoc t.toSb <| .refl t) →
    Γ ⊢[l] u ≡ u' : A →
    Γ ⊢[l] h ≡ h' : .Id A t u →
    Γ ⊢[l'] .idRec t M r u h ≡ .idRec t' M' r' u' h' : M.subst (.snoc u.toSb h)

  | cong_code {Γ A A' l} :
    l < E.uMax →
    Γ ⊢[l] A ≡ A' →
    Γ ⊢[l+1] .code A ≡ .code A' : .univ l

  -- Reductions
  | app_lam' {Γ A B t u l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    (A,l) :: Γ ⊢[l'] t : B →
    Γ ⊢[l] u : A →
    Γ ⊢[l'] .app B (.lam A t) u ≡ t.subst u.toSb : B.subst u.toSb

  | fst_pair' {Γ} {A B t u} {l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[l] t : A →
    Γ ⊢[l'] u : B.subst t.toSb →
    Γ ⊢[l] .fst A B (.pair B t u) ≡ t : A

  | snd_pair' {Γ} {A B t u} {l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[l] t : A →
    Γ ⊢[l'] u : B.subst t.toSb →
    Γ ⊢[l'] .snd A B (.pair B t u) ≡ u : B.subst t.toSb

  | idRec_refl' {Γ A M t r l l'} :
    Γ ⊢[l] A →
    Γ ⊢[l] t : A →
    (.Id (A.subst Expr.wk) (t.subst Expr.wk) (.bvar 0), l) :: (A, l) :: Γ ⊢[l'] M →
    Γ ⊢[l'] r : M.subst (.snoc t.toSb <| .refl t) →
    Γ ⊢[l'] .idRec t M r t (.refl t) ≡ r : M.subst (.snoc t.toSb <| .refl t)

  -- Expansions
  | lam_app' {Γ A B f l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[max l l'] f : .pi A B →
    Γ ⊢[max l l'] f ≡
      .lam A (.app (B.subst (Expr.up Expr.wk)) (f.subst Expr.wk) (.bvar 0)) :
      .pi A B

  | pair_fst_snd' {Γ A B p l l'} :
    Γ ⊢[l] A →
    (A,l) :: Γ ⊢[l'] B →
    Γ ⊢[max l l'] p : .sigma A B →
    Γ ⊢[max l l'] p ≡ .pair B (.fst A B p) (.snd A B p) : .sigma A B

  | code_el {Γ a l} :
    Γ ⊢[l+1] a : .univ l →
    Γ ⊢[l+1] a ≡ .code (.el a) : .univ l

  -- Conversion
  | conv_eq {Γ A A' t t' l} :
    Γ ⊢[l] t ≡ t' : A →
    Γ ⊢[l] A ≡ A' →
    Γ ⊢[l] t ≡ t' : A'

  -- Reflexive-symmetric-transitive closure
  | refl_tm {Γ A t l} :
    Γ ⊢[l] t : A →
    Γ ⊢[l] t ≡ t : A

  | symm_tm' {Γ A t t' l} :
    Γ ⊢[l] A →
    Γ ⊢[l] t ≡ t' : A →
    Γ ⊢[l] t' ≡ t : A

  | trans_tm' {Γ A t t' t'' l} :
    Γ ⊢[l] A →
    Γ ⊢[l] t ≡ t' : A →
    Γ ⊢[l] t' ≡ t'' : A →
    Γ ⊢[l] t ≡ t'' : A
end

/-! ## Redundancy audit (`#154`)

- `EqTm.cong_refl'` and `EqTm.cong_pair'` are removed as primitive constructors and re-proved as
  derived theorems in `HoTTLean/Syntax/Inversion.lean` (with non-circular helpers in
  `HoTTLean/Syntax/Substitution.lean`): `cong_refl'` via `lam'`, `app_lam'`, `cong_app'`, and
  `cong_Id`; `cong_pair'` via `lam'`, `app_lam'`, `cong_app'`, `idRec'`, `idRec_refl'`,
  `cong_idRec'`, and `pair_fst_snd'` — all with zero universe-level bump.
- `EqTm.cong_lam'` is retained as a primitive constructor (to avoid splitting
  `SubstProof.subst_all`): body congruence (`cong_lam_body`) is independent (a `Bool`-tagged `Π`
  model using `isBvar0` separates `λx. x` from `λx. code (el x)`, propagating the tag across
  η-applications `.app (B.subst (Expr.up Expr.wk)) (f.subst Expr.wk) (.bvar 0)` so `lam_app'`
  holds), while domain congruence follows from `cong_lam_body`, `lam_app'`, `app_lam'`, and
  `conv_binder`.
- Partially redundant constructors kept as primitives: `cong_app'` (varying `B`), `cong_fst'` and
  `cong_snd'` (term arg `p`), and `cong_idRec'` (term args `r`, `u`, `h`).
- Primed presuppositions, `WfCtx.snoc`'s `WfCtx Γ`, and `WfTm.ax`'s `WfCtx Γ` remain as
  constructors to avoid circularity before `InvProof.inv_all`. -/

/-! ## Pretty-printers -/

-- FIXME: hovering over this syntax doesn't show docstrings for `WfTp` et al.
scoped syntax:25 term:51 " ∣ " term:51 " ⊢[" term:51 "] " judgment:50 : term

macro_rules
  | `($E ∣ $Γ ⊢[$l:term] $A:term) => ``(WfTp $E $Γ $l $A)
  | `($E ∣ $Γ ⊢[$l:term] $A:term ≡ $B:term) => ``(EqTp $E $Γ $l $A $B)
  | `($E ∣ $Γ ⊢[$l:term] $t:term : $A:term) => ``(WfTm $E $Γ $l $A $t)
  | `($E ∣ $Γ ⊢[$l:term] $t:term ≡ $u:term : $A:term) => ``(EqTm $E $Γ $l $A $t $u)

namespace PrettyPrinting
open Lean PrettyPrinter

@[app_unexpander WfTp]
def WfTp.unexpand : Unexpander
  | `($_ $E $Γ $l $A) => `($E ∣ $Γ ⊢[$l] $A:term)
  | _ => throw ()

@[app_unexpander EqTp]
def EqTp.unexpand : Unexpander
  | `($_ $E $Γ $l $A $A') => `($E ∣ $Γ ⊢[$l] $A:term ≡ $A')
  | _ => throw ()

@[app_unexpander WfTm]
def WfTm.unexpand : Unexpander
  | `($_ $E $Γ $l $A $t) => `($E ∣ $Γ ⊢[$l] $t:term : $A)
  | _ => throw ()

@[app_unexpander EqTm]
def EqTm.unexpand : Unexpander
  | `($_ $E $Γ $l $A $t $t') => `($E ∣ $Γ ⊢[$l] $t:term ≡ $t' : $A)
  | _ => throw ()

end PrettyPrinting

/-! ## Well-formed axiom environments -/

/-- The given axiom environment is well-formed.

Unlike contexts that change via substitutions,
there is usually one fixed axiom environment that definitions 'live' over. -/
/- NOTE:
We can't make inversion for axioms (`E ∣ Γ ⊢[l] 𝒥 ⇏ E.Wf`) true
by making `Axioms.Wf` mutual with typing:
this forces `Axioms` to be finitely supported. -/
abbrev Axioms.Wf (E : Axioms χ) :=
  ∀ ⦃c p⦄, E c = some p → E ∣ [] ⊢[p.val.2] p.val.1

end SynthLean
