import HoTTLean.Frontend.Commands

noncomputable section

declare_theory hott0

namespace HoTT0

hott0 def isSection₀₀ {A B : Type} (f : A → B) (g : B → A) : Type :=
  ∀ (a : A), Identity (g (f a)) a

hott0 def isEquiv₀₀ {A B : Type} (f : A → B) : Type :=
  Σ (g : B → A),
    Σ (h : B → A),
      Σ (_ : isSection₀₀ f g),
        isSection₀₀ h f

hott0 def happly {A : Type} {B : A → Type} {f g : (a : A) → B a} :
    Identity f g → (a : A) → Identity (f a) (g a) :=
  fun h _ => h.rec .rfl

hott0
  /-- HoTT book, Axiom 2.9.3. -/
  axiom funext₀₀ {A : Type} {B : A → Type} (f g : (a : A) → B a) :
    isEquiv₀₀ (@happly _ _ f g)

hott0 def isSection₁₀ {A : Type 1} {B : Type} (f : A → B) (g : B → A) : Type 1 :=
  ∀ (a : A), Identity (g (f a)) a

hott0 def isSection₀₁ {A : Type} {B : Type 1} (f : A → B) (g : B → A) : Type :=
  ∀ (a : A), Identity (g (f a)) a

hott0 def isEquiv₁₀ {A : Type 1} {B : Type} (f : A → B) : Type 1 :=
  Σ (g : B → A),
    Σ (h : B → A),
      Σ (_ : isSection₁₀ f g),
        isSection₀₁ h f

hott0 def isEquiv₁₀_grpd {A : Type 1} {B : Type} (f : A → B) : Type 1 :=
  Σ (g : B → A),
    Σ (_ : isSection₁₀ f g),
      isSection₀₁ g f

hott0 def transport₀ {A B : Type} (h : Identity A B) (a : A) : B :=
  h.rec a

hott0 def isEquiv₀₀_transport₀ {A B : Type} (h : Identity A B) : isEquiv₀₀ (transport₀ h) :=
  h.rec ⟨fun a => a, fun a => a, fun _ => .rfl, fun _ => .rfl⟩

hott0 def Identity.toEquiv₀₀ {A B : Type} : Identity A B → Σ (f : A → B), isEquiv₀₀ f :=
  fun h => ⟨transport₀ h, isEquiv₀₀_transport₀ h⟩

hott0
  /-- The type `A` is (-1)-truncated. -/
  def isProp₀ (A : Type) : Type :=
    ∀ (a a' : A), Identity a a'

hott0
  /-- The type `A` is 0-truncated. -/
  def isSet₀ (A : Type) : Type :=
    ∀ (a b : A), isProp₀ (Identity a b)

hott0
  /-- The univalence axiom for sets. See HoTT book, Axiom 2.10.3. -/
  axiom setUv₀₀ {A B : Type} (A_set : isSet₀ A) (B_set : isSet₀ B) :
    isEquiv₁₀ (@Identity.toEquiv₀₀ A B)

/-! ## Basic path operations -/

hott0
  /-- Action of a function on paths. -/
  def ap.{u, v} {A : Type u} {B : Type v} (f : A → B) {a b : A} (p : Identity a b) :
      Identity (f a) (f b) :=
    p.rec .rfl

/-! ## Bi-invertible equivalence projections and lemmas -/

hott0 def equiv₀₀_inv_r_aux {A B : Type} {f : A → B}
    (e : Σ (g : B → A), Σ (h : B → A), Σ (_ : isSection₀₀ f g), isSection₀₀ h f) : B → A :=
  e.snd.fst

hott0 def equiv₁₀_inv_r_aux {A : Type 1} {B : Type} {f : A → B}
    (e : Σ (g : B → A), Σ (h : B → A), Σ (_ : isSection₁₀ f g), isSection₀₁ h f) : B → A :=
  e.snd.fst

hott0
  /-- Right inverse (section) of a `Type 1 → Type` bi-invertible equivalence. -/
  def equiv₁₀_inv_r {A : Type 1} {B : Type} {f : A → B} (e : isEquiv₁₀ f) : B → A :=
    equiv₁₀_inv_r_aux e

hott0 def equiv₁₀_right_inv_aux {A : Type 1} {B : Type} {f : A → B}
    (e : Σ (g : B → A), Σ (h : B → A), Σ (_ : isSection₁₀ f g), isSection₀₁ h f) :
    isSection₀₁ e.snd.fst f :=
  e.snd.snd.snd

hott0
  /-- Right-inverse witness of a `Type 1 → Type` bi-invertible equivalence. -/
  def equiv₁₀_right_inv {A : Type 1} {B : Type} {f : A → B} (e : isEquiv₁₀ f) :
      isSection₀₁ (equiv₁₀_inv_r e) f :=
    equiv₁₀_right_inv_aux e

hott0
  /-- Function extensionality derived from `funext₀₀`. -/
  def funext₀ {A : Type} {B : A → Type} {f g : (a : A) → B a}
      (h : ∀ (a : A), Identity (f a) (g a)) : Identity f g :=
    equiv₀₀_inv_r_aux (funext₀₀ f g) h

hott0 def retr_of_paths {A B : Type} (f : A → B) (g : B → A) (a : A) (b : B)
    (r : Identity (f a) b) (s : Identity (g (f a)) a) : Identity (f (g b)) b :=
  @Identity.rec B (f a) (fun y _ => Identity (f (g y)) y)
    (@Identity.rec A (g (f a)) (fun z _ => Identity (f (g (f a))) (f z))
      .rfl a s)
    b r

hott0 def equiv_retraction_aux {A B : Type} (f : A → B)
    (e : Σ (g : B → A), Σ (h : B → A), Σ (_ : isSection₀₀ f g), isSection₀₀ h f)
    (b : B) : Identity (f (e.fst b)) b :=
  retr_of_paths f e.fst (e.snd.fst b) b (e.snd.snd.snd b) (e.snd.snd.fst (e.snd.fst b))

hott0
  /-- The left inverse `e.fst` of a bi-invertible equivalence is also a right inverse. -/
  def equiv_retraction {A B : Type} (f : A → B) (e : isEquiv₀₀ f) :
      ∀ (b : B), Identity (f (e.fst b)) b :=
    equiv_retraction_aux f e

/-! ## Set-univalence helpers -/

hott0
  /-- The type path induced by an equivalence between sets via `setUv₀₀`. -/
  def setUv_carrier_eq {A B : Type} (A_set : isSet₀ A) (B_set : isSet₀ B)
      (f : A → B) (e : isEquiv₀₀ f) : Identity A B :=
    equiv₁₀_inv_r (setUv₀₀ A_set B_set) ⟨f, e⟩

hott0
  /-- Right-inverse equation from `setUv₀₀` applied to an equivalence. -/
  def setUv_raw_eq {A B : Type} (A_set : isSet₀ A) (B_set : isSet₀ B)
      (eqv : Σ (f : A → B), isEquiv₀₀ f) :
      Identity (Identity.toEquiv₀₀ (equiv₁₀_inv_r (setUv₀₀ A_set B_set) eqv)) eqv :=
    equiv₁₀_right_inv (setUv₀₀ A_set B_set) eqv

hott0
  /-- Project an equality with `Identity.toEquiv₀₀ p` to an equality on `transport₀ p`. -/
  def toEquiv_fst_eq {A B : Type} (p : Identity A B) (eqv : Σ (f : A → B), isEquiv₀₀ f)
      (h : Identity (Identity.toEquiv₀₀ p) eqv) : Identity (transport₀ p) eqv.fst :=
    @Identity.rec (Σ (f : A → B), isEquiv₀₀ f) (Identity.toEquiv₀₀ p)
      (fun x _ => Identity (transport₀ p) x.fst) .rfl eqv h

hott0
  /-- Transporting along `setUv_carrier_eq` agrees with the underlying equivalence map. -/
  def setUv_transport_eq {A B : Type} (A_set : isSet₀ A) (B_set : isSet₀ B)
      (f : A → B) (e : isEquiv₀₀ f) :
      Identity (transport₀ (setUv_carrier_eq A_set B_set f e)) f :=
    toEquiv_fst_eq (setUv_carrier_eq A_set B_set f e) ⟨f, e⟩ (setUv_raw_eq A_set B_set ⟨f, e⟩)

hott0
  /-- Transporting a binary operation along a path whose transport equals `f`
  conjugates the operation by `f` and its left inverse `e.fst`. -/
  def transport_op_of_eq {A B : Type} (p : Identity A B) (f : A → B)
      (e : Σ (g : B → A), Σ (h : B → A), Σ (_ : isSection₀₀ f g), isSection₀₀ h f)
      (hf : Identity (transport₀ p) f) (op : A → A → A) (b₁ b₂ : B) :
      Identity
        (@Identity.rec Type A (fun X _ => X → X → X) op B p b₁ b₂)
        (f (op (e.fst b₁) (e.fst b₂))) :=
    @Identity.rec Type A
      (fun X q => ∀ (g : A → X)
        (eg : Σ (k : X → A), Σ (h : X → A), Σ (_ : isSection₀₀ g k), isSection₀₀ h g),
        Identity (transport₀ q) g → ∀ (x₁ x₂ : X),
          Identity
            (@Identity.rec Type A (fun Y _ => Y → Y → Y) op X q x₁ x₂)
            (g (op (eg.fst x₁) (eg.fst x₂))))
      (fun g eg hg =>
        @Identity.rec (A → A) (fun a => a)
          (fun g' _ => ∀
            (eg' : Σ (k : A → A), Σ (h : A → A),
              Σ (_ : isSection₀₀ g' k), isSection₀₀ h g')
            (x₁ x₂ : A),
            Identity (op x₁ x₂) (g' (op (eg'.fst x₁) (eg'.fst x₂))))
          (fun eg' x₁ x₂ =>
            @Identity.rec A (eg'.fst x₁)
              (fun y₁ _ => Identity (op y₁ x₂) (op (eg'.fst x₁) (eg'.fst x₂)))
              (@Identity.rec A (eg'.fst x₂)
                (fun y₂ _ => Identity (op (eg'.fst x₁) y₂) (op (eg'.fst x₁) (eg'.fst x₂)))
                .rfl x₂ (eg'.snd.snd.fst x₂))
              x₁ (eg'.snd.snd.fst x₁))
          g hg eg)
      B p f e hf b₁ b₂

hott0
  /-- Action of transport along a set-univalence path on a binary operation. -/
  def transport_op {A B : Type} (A_set : isSet₀ A) (B_set : isSet₀ B)
      (f : A → B) (e : isEquiv₀₀ f) (op : A → A → A) (b₁ b₂ : B) :
      Identity
        (@Identity.rec Type A (fun X _ => X → X → X) op B
          (setUv_carrier_eq A_set B_set f e) b₁ b₂)
        (f (op (e.fst b₁) (e.fst b₂))) :=
    transport_op_of_eq
      (setUv_carrier_eq A_set B_set f e) f e
      (setUv_transport_eq A_set B_set f e) op b₁ b₂

/-! ## Structure identity principle for set-magmas -/

hott0
  /-- A magma is a type equipped with a binary operation. -/
  def magma : Type 1 :=
    Σ (A : Type), A → A → A

hott0
  /-- The underlying carrier type of a magma. -/
  def magma.carrier (M : magma) : Type :=
    M.fst

hott0
  /-- The binary operation of a magma. -/
  def magma.op (M : magma) : M.carrier → M.carrier → M.carrier :=
    M.snd

hott0
  /-- An equivalence (isomorphism) between two magmas. -/
  def magma_equiv (M N : magma) : Type :=
    Σ (f : M.carrier → N.carrier),
      Σ (_ : isEquiv₀₀ f),
        ∀ (x y : M.carrier), Identity (f (M.op x y)) (N.op (f x) (f y))

hott0
  /-- Two magmas are equal given a carrier path whose transport agrees with a homomorphism. -/
  def magma_eq_of_carrier_eq {M N : magma}
      (p : Identity M.carrier N.carrier)
      (f : M.carrier → N.carrier)
      (hf : Identity (transport₀ p) f)
      (hom : ∀ (x y : M.carrier), Identity (f (M.op x y)) (N.op (f x) (f y))) :
      Identity M N :=
    @Identity.rec Type M.carrier
      (fun B q => ∀ (op₂ : B → B → B) (g : M.carrier → B),
        Identity (transport₀ q) g →
        (∀ (x y : M.carrier), Identity (g (M.op x y)) (op₂ (g x) (g y))) →
        Identity M ⟨B, op₂⟩)
      (fun op₂ g hg hom' =>
        @Identity.rec (M.carrier → M.carrier) (fun a => a)
          (fun g' _ =>
            (∀ (x y : M.carrier), Identity (g' (M.op x y)) (op₂ (g' x) (g' y))) →
            Identity M ⟨M.carrier, op₂⟩)
          (fun hom'' =>
            ap.{0, 1} (fun op => (⟨M.carrier, op⟩ : magma))
              (funext₀ (fun x => funext₀ (fun y => hom'' x y))))
          g hg hom')
      N.carrier p N.op f hf hom

hott0
  /-- Equivalent magmas whose underlying types are sets are equal. -/
  def magma_eq_of_equiv {M N : magma}
      (M_set : isSet₀ M.carrier) (N_set : isSet₀ N.carrier)
      (e : magma_equiv M N) : Identity M N :=
    magma_eq_of_carrier_eq
      (setUv_carrier_eq M_set N_set e.fst e.snd.fst)
      e.fst
      (setUv_transport_eq M_set N_set e.fst e.snd.fst)
      e.snd.snd

end HoTT0
