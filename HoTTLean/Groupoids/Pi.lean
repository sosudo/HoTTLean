import HoTTLean.Groupoids.Sigma
import HoTTLean.ForMathlib.CategoryTheory.Whiskering
import HoTTLean.ForMathlib.CategoryTheory.NatTrans

universe v u v₁ u₁ v₂ u₂ v₃ u₃

noncomputable section

namespace CategoryTheory

section
variable {A B : Type*} [Category A] [Category B] (F : B ⥤ A)

/-- A strict section of a functor `F : B ⥤ A`. -/
@[ext]
structure SectionObj where
  toFunctor : A ⥤ B
  comp_eq : toFunctor ⋙ F = 𝟭 A

/-- A vertical natural transformation between strict sections of `F : B ⥤ A`. -/
@[ext]
structure SectionHom {F : B ⥤ A} (s t : SectionObj F) where
  natTrans : s.toFunctor ⟶ t.toFunctor
  map_app : ∀ a : A, F.map (natTrans.app a) =
    eqToHom (by
      have hs := Functor.congr_obj s.comp_eq a
      have ht := Functor.congr_obj t.comp_eq a
      simpa using hs.trans ht.symm)

abbrev Section := SectionObj F

instance : Category (Section F) where
  Hom s t := SectionHom s t
  id s := ⟨𝟙 s.toFunctor, fun a => by simp⟩
  comp α β := ⟨α.natTrans ≫ β.natTrans, fun a => by
    simp [α.map_app, β.map_app]⟩
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

@[simp] lemma Section.id_natTrans (s : Section F) :
    (𝟙 s : s ⟶ s).natTrans = 𝟙 s.toFunctor := rfl

@[simp] lemma Section.comp_natTrans {s t u : Section F} (α : s ⟶ t) (β : t ⟶ u) :
    (α ≫ β).natTrans = α.natTrans ≫ β.natTrans := rfl

@[simps]
def Section.ι : Section F ⥤ (A ⥤ B) where
  obj s := s.toFunctor
  map α := α.natTrans

end

instance {A B : Type*} [Category A] [Groupoid B] (F : B ⥤ A) :
    IsGroupoid (Section F) where
  all_isIso {s t} f := by
    have : IsIso f.natTrans := inferInstance
    refine ⟨⟨⟨inv f.natTrans, fun a => ?_⟩, ?_, ?_⟩⟩
    · have hf := f.map_app a
      have hinv : (inv f.natTrans).app a = inv (f.natTrans.app a) := by
        apply IsIso.eq_inv_of_hom_inv_id
        simp
      rw [hinv, Functor.map_inv]
      apply IsIso.inv_eq_of_hom_inv_id
      rw [hf, eqToHom_trans, eqToHom_refl]
    · apply SectionHom.ext; exact IsIso.hom_inv_id f.natTrans
    · apply SectionHom.ext; exact IsIso.inv_hom_id f.natTrans

instance Section.groupoid {A B : Type*} [Category A] [Groupoid B] (F : B ⥤ A) :
    Groupoid (Section F) :=
  Groupoid.ofIsGroupoid

end CategoryTheory

namespace GroupoidModel

open CategoryTheory Opposite Functor.Groupoidal

end GroupoidModel

namespace GroupoidModel

open CategoryTheory Opposite Functor.Groupoidal

attribute [local simp] eqToHom_map Grpd.id_eq_id Grpd.comp_eq_comp Functor.id_comp Functor.comp_id

namespace FunctorOperation
section

open CategoryTheory.Functor

variable {Γ : Type u₂} [Groupoid.{v₂} Γ] (A B : Γ ⥤ Grpd.{v₁,u₁})

/--
The functor that, on objects `G : A.obj x ⥤ B.obj x` acts by
creating the map on the right,
by taking the inverse of `f : x ⟶ y` in the groupoid
         A f
  A x --------> A y
   |             .
   |             |
   |             .
G  |             | conjugating A B f G
   |             .
   V             V
  B x --------> B y
         B f
-/

@[simp]
def conjugating' {x y : Γ} (f : x ⟶ y) : (A.obj x ⥤ B.obj x) ⥤
    (A.obj y ⥤ B.obj y) :=
  whiskeringLeftObjWhiskeringRightObj (A.map (inv f)) (B.map f)

def conjugating {x y : Γ} (f : x ⟶ y) : (A.obj x ⥤ B.obj x) ⥤
    (A.obj y ⥤ B.obj y) :=
  conjugating' A B f

lemma conjugating_obj {x y : Γ} (f : x ⟶ y) (s : A.obj x ⥤ B.obj x) :
    (conjugating A B f).obj s = A.map (inv f) ⋙ s ⋙ B.map f := by
  rfl

lemma conjugating_map {x y : Γ} (f : x ⟶ y) {s1 s2 : A.obj x ⥤ B.obj x} (h : s1 ⟶ s2) :
    (conjugating A B f).map h =
    whiskerRight (whiskerLeft (A.map (inv f)) h) (B.map f) := by
  rfl

@[simp] lemma conjugating_id (x : Γ) : conjugating A B (𝟙 x) = 𝟭 _ := by
  simp [conjugating]

@[simp] lemma conjugating_comp (x y z : Γ) (f : x ⟶ y) (g : y ⟶ z) :
    conjugating A B (f ≫ g) = conjugating A B f ⋙ conjugating A B g := by
  simp [conjugating]

@[simp] lemma conjugating_comp_map {Δ : Type u₃} [Groupoid.{v₃} Δ] (σ : Δ ⥤ Γ)
    {x y} (f : x ⟶ y) : conjugating (σ ⋙ A) (σ ⋙ B) f = conjugating A B (σ.map f) := by
  simp [conjugating]

end

namespace Section

variable {Γ : Type u₂} [Groupoid.{v₂} Γ] {A : Γ ⥤ Grpd.{u₁,u₁}}
  {B : Γ ⥤ Grpd.{u₁,u₁}} (φ : B ⟶ A)

def functorObj (x : Γ) : Grpd.{u₁,u₁} := Grpd.of (Section (φ.app x))

theorem obj_hext {A A' : Grpd.{u₁,u₁}} (hA : A ≍ A') {B B' : Grpd.{u₁,u₁}} (hB : B ≍ B')
    {F : A ⟶ B} {F' : A' ⟶ B'} (hF : F ≍ F') (x : Section F) (x' : Section F')
    (hx : x.toFunctor ≍ x'.toFunctor) : x ≍ x' := by
  subst hA hB hF
  exact heq_of_eq (SectionObj.ext (eq_of_heq hx))

theorem hom_hext {A A' : Grpd.{u₁,u₁}} (hA : A ≍ A') {B B' : Grpd.{u₁,u₁}} (hB : B ≍ B')
    {F : A ⟶ B} {F' : A' ⟶ B'} (hF : F ≍ F') {x y : Section F} {x' y' : Section F'}
    {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x ≍ x')
    (hy : y ≍ y') (hf : f.natTrans ≍ f'.natTrans) :
    f ≍ f' := by
  subst hA hB hF hx hy
  exact heq_of_eq (SectionHom.ext (eq_of_heq hf))

theorem hom_hext' {A A' : Grpd.{u₁,u₁}} (hA : A ≍ A') {B B' : Grpd.{u₁,u₁}} (hB : B ≍ B')
    {F : A ⟶ B} {F' : A' ⟶ B'} (hF : F ≍ F') {x y : Section F} {x' y' : Section F'}
    {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x ≍ x')
    (hy : y ≍ y') (hf : ∀ k k', k ≍ k' → f.natTrans.app k ≍ f'.natTrans.app k') :
    f ≍ f' := by
  subst hA hB hF hx hy
  refine heq_of_eq (SectionHom.ext (NatTrans.ext (funext fun k => eq_of_heq (hf k k HEq.rfl))))

section

variable {x y : Γ} (f : x ⟶ y)

/-- The functorial action of `pi` on a morphism `f : x ⟶ y` in `Γ`
is given by "conjugation". -/
def functorMap : functorObj φ x ⥤ functorObj φ y where
  obj s := {
    toFunctor := (conjugating A B f).obj s.toFunctor
    comp_eq := by
      have hn : B.map f ⋙ φ.app y = φ.app x ⋙ A.map f := by
        simpa only [Grpd.comp_eq_comp] using φ.naturality f
      change (A.map (inv f) ⋙ s.toFunctor ⋙ B.map f) ⋙ φ.app y = 𝟭 _
      calc
        _ = A.map (inv f) ⋙ (s.toFunctor ⋙ φ.app x) ⋙ A.map f := by
          rw [Functor.assoc, Functor.assoc, hn]
          simp only [Functor.assoc]
        _ = _ := by rw [s.comp_eq]; simp [← Grpd.comp_eq_comp] }
  map {s t} α := {
    natTrans := (conjugating A B f).map α.natTrans
    map_app := fun a => by
      have hn : B.map f ⋙ φ.app y = φ.app x ⋙ A.map f := by
        simpa only [Grpd.comp_eq_comp] using φ.naturality f
      change (φ.app y).map ((B.map f).map (α.natTrans.app ((A.map (inv f)).obj a))) = _
      rw [← Functor.comp_map, Functor.congr_hom hn, Functor.comp_map, α.map_app]
      simp only [eqToHom_map, eqToHom_trans]
      rfl }
  map_id s := by
    apply SectionHom.ext; ext a
    change (B.map f).map (𝟙 _) = 𝟙 _
    exact (B.map f).map_id _
  map_comp α β := by
    apply SectionHom.ext; ext a
    change (B.map f).map (α.natTrans.app _ ≫ β.natTrans.app _) =
      (B.map f).map (α.natTrans.app _) ≫ (B.map f).map (β.natTrans.app _)
    exact (B.map f).map_comp _ _

set_option backward.isDefEq.respectTransparency false in
def functor : Γ ⥤ Grpd.{u₁,u₁} where
  obj := functorObj φ
  map := functorMap φ
  map_id x := by
    fapply CategoryTheory.Functor.ext
    · intro s; exact SectionObj.ext (by simp [functorMap])
    · intro s t α
      apply SectionHom.ext
      ext a
      have heq : ∀ {s₁ t₁ s₂ t₂ : Section (φ.app x)}
          (hs : s₂ = s₁) (ht : t₁ = t₂) (β : s₁ ⟶ t₁),
          (eqToHom hs ≫ β ≫ eqToHom ht).natTrans.app a =
          eqToHom (by subst hs; rfl) ≫ β.natTrans.app a ≫ eqToHom (by subst ht; rfl) := by
        rintro _ _ _ _ rfl rfl _; simp
      rw [heq]
      simp only [functorMap, conjugating_map, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.id_map, Grpd.id_eq_id, ← heq_eq_eq, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      have h0 : (A.map (inv (𝟙 x))).obj a = a := by
        rw [IsIso.inv_id, CategoryTheory.Functor.map_id, Grpd.id_eq_id]
        rfl
      have hB : B.map (𝟙 x) = 𝟭 (B.obj x) := by
        rw [CategoryTheory.Functor.map_id, Grpd.id_eq_id]
      have hobj : ∀ {a' b' : A.obj x} (hab : a' = b'),
          α.natTrans.app a' ≍ α.natTrans.app b' := by rintro _ _ rfl; rfl
      rw [hB]
      exact hobj h0
  map_comp f g := by
    fapply CategoryTheory.Functor.ext
    · intro s; exact SectionObj.ext (by simp [functorMap])
    · intro s t α
      apply SectionHom.ext
      ext a
      have heq : ∀ {s₁ t₁ s₂ t₂ : Section (φ.app _)}
          (hs : s₂ = s₁) (ht : t₁ = t₂) (β : s₁ ⟶ t₁),
          (eqToHom hs ≫ β ≫ eqToHom ht).natTrans.app a =
          eqToHom (by subst hs; rfl) ≫ β.natTrans.app a ≫ eqToHom (by subst ht; rfl) := by
        rintro _ _ _ _ rfl rfl _; simp
      rw [heq]
      simp only [functorMap, conjugating_map, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        ← heq_eq_eq, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      have h0 : (A.map (inv (f ≫ g))).obj a =
          (A.map (inv f)).obj ((A.map (inv g)).obj a) := by
        rw [IsIso.inv_comp, A.map_comp]; rfl
      have hB : B.map (f ≫ g) = B.map f ⋙ B.map g := by
        rw [B.map_comp]; rfl
      have hobj : ∀ {a' b' : A.obj _} (hab : a' = b'),
          (B.map g).map ((B.map f).map (α.natTrans.app a')) ≍
          (B.map g).map ((B.map f).map (α.natTrans.app b')) := by rintro _ _ rfl; rfl
      rw [hB]
      exact hobj h0

set_option backward.isDefEq.respectTransparency false in
lemma functor_comp {Δ : Type u₃} [Groupoid.{v₃} Δ] (σ : Δ ⥤ Γ) :
    functor (A := σ ⋙ A) (B := σ ⋙ B) (Functor.whiskerLeft σ φ) =
    σ ⋙ functor φ := by
  fapply CategoryTheory.Functor.ext
  · intro x; rfl
  · intro x y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    fapply CategoryTheory.Functor.ext
    · intro s
      apply SectionObj.ext
      dsimp [functor, functorMap, conjugating]
      rw [Functor.map_inv]
    · intro s t α
      apply SectionHom.ext
      ext a
      have heq : ∀ {s₁ t₁ s₂ t₂ : Section ((Functor.whiskerLeft σ φ).app y)}
          (hs : s₂ = s₁) (ht : t₁ = t₂) (β : s₁ ⟶ t₁),
          (eqToHom hs ≫ β ≫ eqToHom ht).natTrans.app a =
          eqToHom (by subst hs; rfl) ≫ β.natTrans.app a ≫ eqToHom (by subst ht; rfl) := by
        rintro _ _ _ _ rfl rfl _; simp
      rw [heq]
      simp only [Functor.whiskerLeft_app, ← heq_eq_eq, heq_eqToHom_comp_iff,
        heq_comp_eqToHom_iff]
      have hinv : (A.map (σ.map (inv f))).obj a = (A.map (inv (σ.map f))).obj a := by
        rw [Functor.map_inv]
      have hobj : ∀ {a' b' : A.obj (σ.obj x)} (_hab : a' = b'),
          (B.map (σ.map f)).map (α.natTrans.app a') ≍
          (B.map (σ.map f)).map (α.natTrans.app b') := by
        rintro _ _ rfl; rfl
      exact hobj hinv

@[simp]
lemma functor_map_map {s t} (α : s ⟶ t) : (((functor φ).map f).map α).natTrans =
    Functor.whiskerRight (Functor.whiskerLeft (A.map (inv f)) α.natTrans) (B.map f) :=
  rfl

end

section

variable (app : (x : Γ) → A.obj x ⥤ B.obj x)
  (twoCell : ∀ {x y : Γ} (g : x ⟶ y), A.map (inv g) ⋙ app x ⋙ B.map g ⟶ app y)
  (twoCell_id : ∀ x : Γ, twoCell (𝟙 x) = eqToHom (by simp))
  (twoCell_comp : ∀ {x y z : Γ} (f : x ⟶ y) (g : y ⟶ z),
    twoCell (f ≫ g) = eqToHom (by simp [← Grpd.comp_eq_comp]) ≫
      Functor.whiskerLeft (A.map (inv g)) (Functor.whiskerRight (twoCell f) (B.map g)) ≫
      twoCell g)

private lemma mapOfTwoCell_aux {A : Γ ⥤ Grpd.{u₁,u₁}} {x y : Γ} (g : x ⟶ y) (a : A.obj x) :
    (A.map (inv g)).obj ((A.map g).obj a) = a := by
  simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]

private def mapOfTwoCellFib {x y : ∫ A} (f : x ⟶ y) :
    (B.map f.base).obj ((app x.base).obj x.fiber) ⟶ (app y.base).obj y.fiber :=
  eqToHom (by
    have h := mapOfTwoCell_aux (A := A) f.base x.fiber
    exact congrArg (fun k => (B.map f.base).obj ((app x.base).obj k)) h.symm) ≫
  (twoCell f.base).app ((A.map f.base).obj x.fiber) ≫
  (app y.base).map f.fiber

set_option backward.isDefEq.respectTransparency false in
private lemma mapOfTwoCellFib_id (twoCell_id : ∀ x : Γ, twoCell (𝟙 x) = eqToHom (by simp))
    (x : ∫ A) :
    mapOfTwoCellFib app twoCell (𝟙 x) = eqToHom (by simp) := by
  simp only [mapOfTwoCellFib, Functor.Groupoidal.id_base, twoCell_id,
    Functor.Groupoidal.id_fiber, eqToHom_app, eqToHom_map, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private lemma mapOfTwoCellFib_comp
    (twoCell_comp : ∀ {x y z : Γ} (f : x ⟶ y) (g : y ⟶ z),
      twoCell (f ≫ g) = eqToHom (by simp [← Grpd.comp_eq_comp]) ≫
        Functor.whiskerLeft (A.map (inv g)) (Functor.whiskerRight (twoCell f) (B.map g)) ≫
        twoCell g)
    {x y z : ∫ A} (f : x ⟶ y) (g : y ⟶ z) :
    mapOfTwoCellFib app twoCell (f ≫ g) = eqToHom (by simp) ≫
    (B.map g.base).map (mapOfTwoCellFib app twoCell f) ≫
    mapOfTwoCellFib app twoCell g := by
  dsimp only [mapOfTwoCellFib]
  simp only [Functor.Groupoidal.comp_base, Functor.Groupoidal.comp_fiber]
  rw [twoCell_comp f.base g.base]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    eqToHom_app, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
  have hnat := (twoCell g.base).naturality ((A.map g.base).map f.fiber)
  dsimp only [Functor.comp_map] at hnat
  have hfgA : (A.map (f.base ≫ g.base)).obj x.fiber =
      (A.map g.base).obj ((A.map f.base).obj x.fiber) :=
    Functor.congr_obj (A.map_comp f.base g.base) x.fiber
  have hfgB : ∀ k, (B.map (f.base ≫ g.base)).obj k =
      (B.map g.base).obj ((B.map f.base).obj k) :=
    Functor.congr_obj (B.map_comp f.base g.base)
  have h1 : (A.map (inv g.base)).obj ((A.map (f.base ≫ g.base)).obj x.fiber) =
      (A.map f.base).obj x.fiber :=
    (congrArg (A.map (inv g.base)).obj hfgA).trans
      (mapOfTwoCell_aux (A := A) g.base ((A.map f.base).obj x.fiber))
  have hcell : ∀ {a b : A.obj y.base} (hab : a = b),
      (B.map g.base).map ((twoCell f.base).app a) ≍
      (B.map g.base).map ((twoCell f.base).app b) := by
    rintro a b rfl; rfl
  have hinv_fg : (A.map (inv (f.base ≫ g.base))).obj ((A.map (f.base ≫ g.base)).obj x.fiber) =
      (A.map (inv f.base)).obj ((A.map (inv g.base)).obj
        ((A.map (f.base ≫ g.base)).obj x.fiber)) := by
    rw [IsIso.inv_comp, A.map_comp]
    rfl
  have h2 : (A.map (inv g.base)).obj ((A.map g.base).obj ((A.map f.base).obj x.fiber)) =
      (A.map f.base).obj x.fiber :=
    mapOfTwoCell_aux (A := A) g.base ((A.map f.base).obj x.fiber)
  have h3 : (A.map (inv g.base)).obj ((A.map g.base).obj y.fiber) = y.fiber :=
    mapOfTwoCell_aux (A := A) g.base y.fiber
  let hcast : ∀ {a : A.obj y.base} {c : A.obj z.base} (_hc : (A.map (inv g.base)).obj c = a),
      (B.map g.base).obj ((app y.base).obj a) ⟶
      (B.map g.base).obj ((app y.base).obj ((A.map (inv g.base)).obj c)) :=
    fun hc => eqToHom (congrArg (fun k => (B.map g.base).obj ((app y.base).obj k)) hc.symm)
  have heq :
      (B.map g.base).map ((twoCell f.base).app
        ((A.map (inv g.base)).obj ((A.map (f.base ≫ g.base)).obj x.fiber))) ≫
      hcast rfl ≫
      (twoCell g.base).app ((A.map (f.base ≫ g.base)).obj x.fiber) ≍
      (B.map g.base).map ((twoCell f.base).app ((A.map f.base).obj x.fiber)) ≫
      hcast h2 ≫
      (twoCell g.base).app ((A.map g.base).obj ((A.map f.base).obj x.fiber)) := by
    have hcomp_heq : ∀ {a b : A.obj y.base} (_hab : a = b)
        {c d : A.obj z.base} (_hcd : c = d)
        (hc : (A.map (inv g.base)).obj c = a) (hd : (A.map (inv g.base)).obj d = b),
        (B.map g.base).map ((twoCell f.base).app a) ≫ hcast hc ≫ (twoCell g.base).app c ≍
        (B.map g.base).map ((twoCell f.base).app b) ≫ hcast hd ≫ (twoCell g.base).app d := by
      rintro a _ rfl c _ rfl _ _; rfl
    exact hcomp_heq h1 hfgA rfl h2
  have hmap_y :
      (B.map g.base).map ((app y.base).map
        ((A.map (inv g.base)).map ((A.map g.base).map f.fiber))) ≍
      (B.map g.base).map ((app y.base).map f.fiber) := by
    have hcomp := A.map_comp g.base (inv g.base)
    have hid := hcomp.symm.trans (by rw [IsIso.hom_inv_id, A.map_id])
    have hm : (A.map (inv g.base)).map ((A.map g.base).map f.fiber) ≍ f.fiber := by
      have := Functor.congr_hom hid f.fiber
      simpa [Grpd.comp_eq_comp, Grpd.id_eq_id, ← heq_eq_eq] using this
    have hcong : ∀ {a₁ b₁ a₂ b₂ : A.obj y.base} (_ha : a₁ = a₂) (_hb : b₁ = b₂)
        (u : a₁ ⟶ b₁) (v : a₂ ⟶ b₂), u ≍ v →
        (B.map g.base).map ((app y.base).map u) ≍ (B.map g.base).map ((app y.base).map v) := by
      rintro _ _ _ _ rfl rfl _ _ huv; cases eq_of_heq huv; rfl
    exact hcong h2 h3 _ _ hm
  have hL1 :
      (B.map g.base).map ((twoCell f.base).app
        ((A.map (inv g.base)).obj ((A.map (f.base ≫ g.base)).obj x.fiber))) ≫
      hcast rfl ≫
      (twoCell g.base).app ((A.map (f.base ≫ g.base)).obj x.fiber) ≫
      eqToHom (congrArg (app z.base).obj hfgA) ≫
      (app z.base).map ((A.map g.base).map f.fiber) ≍
      (B.map g.base).map ((twoCell f.base).app ((A.map f.base).obj x.fiber)) ≫
      (B.map g.base).map ((app y.base).map f.fiber) ≫
      hcast h3 ≫
      (twoCell g.base).app ((A.map g.base).obj y.fiber) := by
    have heq' :
        ((B.map g.base).map ((twoCell f.base).app
          ((A.map (inv g.base)).obj ((A.map (f.base ≫ g.base)).obj x.fiber))) ≫
        hcast rfl ≫
        (twoCell g.base).app ((A.map (f.base ≫ g.base)).obj x.fiber)) ≫
        (eqToHom (congrArg (app z.base).obj hfgA) ≫
          (app z.base).map ((A.map g.base).map f.fiber)) ≍
        ((B.map g.base).map ((twoCell f.base).app ((A.map f.base).obj x.fiber)) ≫
        hcast h2 ≫
        (twoCell g.base).app ((A.map g.base).obj ((A.map f.base).obj x.fiber))) ≫
        (app z.base).map ((A.map g.base).map f.fiber) :=
      heq_comp (by rw [h1]) (by rw [hfgA]) rfl heq (eqToHom_comp_heq _ _)
    refine HEq.trans (by simpa only [Category.assoc] using heq') ?_
    refine heq_comp rfl rfl rfl HEq.rfl ?_
    rw [← hnat, ← Category.assoc]
    have hnat_y :
        (hcast h2 ≫ (B.map g.base).map ((app y.base).map
          ((A.map (inv g.base)).map ((A.map g.base).map f.fiber)))) ≍
        (B.map g.base).map ((app y.base).map f.fiber) ≫ hcast h3 := by
      dsimp only [hcast]
      simp only [eqToHom_comp_heq_iff, heq_comp_eqToHom_iff]
      exact hmap_y
    exact (heq_comp rfl (by rw [h3]) rfl hnat_y HEq.rfl).trans
      (heq_of_eq (Category.assoc _ _ _))
  simp only [← heq_eq_eq, eqToHom_comp_heq_iff, heq_eqToHom_comp_iff]
  have hdrop :
      hcast rfl ≫
      (twoCell g.base).app ((A.map (f.base ≫ g.base)).obj x.fiber) =
      (twoCell g.base).app ((A.map (f.base ≫ g.base)).obj x.fiber) := by
    simp [hcast]
  have hL1' :
      (B.map g.base).map ((twoCell f.base).app
        ((A.map (inv g.base)).obj ((A.map (f.base ≫ g.base)).obj x.fiber))) ≫
      (twoCell g.base).app ((A.map (f.base ≫ g.base)).obj x.fiber) ≫
      eqToHom (congrArg (app z.base).obj hfgA) ≫
      (app z.base).map ((A.map g.base).map f.fiber) ≍
      (B.map g.base).map ((twoCell f.base).app ((A.map f.base).obj x.fiber)) ≫
      (B.map g.base).map ((app y.base).map f.fiber) ≫
      hcast h3 ≫
      (twoCell g.base).app ((A.map g.base).obj y.fiber) := by
    rw [← hdrop, Category.assoc]
    exact hL1
  simp only [← Category.assoc] at hL1' ⊢
  exact heq_comp (by dsimp only [Functor.comp_obj]; rw [h1]) rfl rfl hL1' HEq.rfl

def mapStrongTrans : ∫ A ⥤ ∫ B :=
  Functor.Groupoidal.functorTo (Functor.Groupoidal.forget)
    (fun x => (app x.base).obj x.fiber)
    (mapOfTwoCellFib app twoCell)
    (mapOfTwoCellFib_id app twoCell twoCell_id)
    (mapOfTwoCellFib_comp app twoCell twoCell_comp)

@[simp]
lemma mapStrongTrans_obj_base (x) :
    ((mapStrongTrans app twoCell twoCell_id twoCell_comp).obj x).base = x.base :=
  rfl

@[simp]
lemma mapStrongTrans_obj_fiber (x) :
    ((mapStrongTrans app twoCell twoCell_id twoCell_comp).obj x).fiber =
    (app x.base).obj x.fiber :=
  rfl

@[simp]
lemma mapStrongTrans_map_base {x y} (f : x ⟶ y) :
    ((mapStrongTrans app twoCell twoCell_id twoCell_comp).map f).base = f.base :=
  rfl

lemma mapStrongTrans_map_fiber {x y} (f : x ⟶ y) :
    ((mapStrongTrans app twoCell twoCell_id twoCell_comp).map f).fiber =
    eqToHom (by
      have h := mapOfTwoCell_aux (A := A) f.base x.fiber
      exact congrArg (fun k => (B.map f.base).obj ((app x.base).obj k)) h.symm) ≫
    (twoCell f.base).app ((A.map f.base).obj x.fiber) ≫
    (app y.base).map f.fiber :=
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma mapStrongTrans_comp_map_self (happ : ∀ x, app x ⋙ φ.app x = 𝟭 _)
    (htwoCell : ∀ {x y} (g : x ⟶ y) (a : A.obj y),
      (φ.app y).map ((twoCell g).app a) =
      eqToHom (by
        have h1 := Functor.congr_obj (φ.naturality g) ((app x).obj ((A.map (inv g)).obj a))
        have h2 := Functor.congr_obj (happ x) ((A.map (inv g)).obj a)
        have h3 := Functor.congr_obj (happ y) a
        change (φ.app y).obj ((B.map g).obj ((app x).obj ((A.map (inv g)).obj a))) =
          (φ.app y).obj ((app y).obj a)
        calc _ = (A.map g).obj ((φ.app x).obj ((app x).obj ((A.map (inv g)).obj a))) := h1
          _ = (A.map g).obj ((A.map (inv g)).obj a) := congrArg (A.map g).obj h2
          _ = a := by simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]
          _ = (φ.app y).obj ((app y).obj a) := h3.symm)) :
    mapStrongTrans app twoCell twoCell_id twoCell_comp ⋙ map φ = 𝟭 _ := by
  apply Functor.Groupoidal.FunctorTo.hext
  · rfl
  · intro x
    exact heq_of_eq (Functor.congr_obj (happ x.base) x.fiber)
  · intro x y f
    simp only [Functor.comp_obj, Functor.comp_map, map_map_fiber, mapStrongTrans_map_fiber,
      Functor.map_comp, eqToHom_map, htwoCell, eqToHom_trans_assoc,
      Functor.id_map, eqToHom_comp_heq_iff]
    change (φ.app y.base).map ((app y.base).map f.fiber) ≍ f.fiber
    rw [show (φ.app y.base).map ((app y.base).map f.fiber) =
        eqToHom _ ≫ f.fiber ≫ eqToHom _ from Functor.congr_hom (happ y.base) f.fiber]
    simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    rfl

end

end Section

section
variable {Γ : Type u₂} [Groupoid.{v₂} Γ] (A : Γ ⥤ Grpd.{u₁,u₁}) (B : ∫(A) ⥤ Grpd.{u₁,u₁})

section

def sigma.fstNatTrans : sigma A B ⟶ A where
  app x := forget
  naturality x y f:= by rfl

@[simp]
lemma sigma.fstNatTrans_app (x) : (fstNatTrans A B).app x = Functor.Groupoidal.forget :=
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma sigma.map_fstNatTrans_eq : map (fstNatTrans A B) = (assoc B).inv ⋙ forget := by
  apply Functor.Groupoidal.FunctorTo.hext
  · rfl
  · intro x; rfl
  · intro x y f
    simp only [map_map_fiber, fstNatTrans_app, forget_map, Functor.comp_map,
      assoc_inv_map_base_fiber, eqToHom_comp_heq_iff]
    rfl

end
/-- The formation rule for Π-types for the unstructured universe `smallU`
as operations between functors.

The functorial action of `pi` on a morphism `f : x ⟶ y` in `Γ`
is given by "conjugation". -/
@[simps!] def pi : Γ ⥤ Grpd.{u₁,u₁} := Section.functor (A := A)
  (B := sigma A B) (sigma.fstNatTrans A B)

lemma pi.obj_hext {A A' : Γ ⥤ Grpd.{u₁,u₁}} (hA : A ≍ A') {B : ∫ A ⥤ Grpd.{u₁,u₁}}
    {B' : ∫ A' ⥤ Grpd.{u₁,u₁}} (hB : B ≍ B') (x : Γ)
    (f : (pi A B).obj x) (f' : (pi A' B').obj x) (hf : f.toFunctor ≍ f'.toFunctor) : f ≍ f' := by
  subst hA hB
  exact heq_of_eq (SectionObj.ext (eq_of_heq hf))

end

section

variable {Γ : Type u₂} [Groupoid.{v₂} Γ] (A : Γ ⥤ Grpd.{u₁,u₁}) (B : ∫(A) ⥤ Grpd.{u₁,u₁})
  {Δ : Type u₃} [Groupoid.{v₃} Δ] (σ : Δ ⥤ Γ)

lemma conjugating_comp_sigma {x y} (f : x ⟶ y):
    conjugating (σ ⋙ A) (sigma (σ ⋙ A) (pre A σ ⋙ B)) f ≍
    conjugating A (sigma A B) (σ.map f) := by
  rw! [← sigma_naturality]
  rw [conjugating_comp_map]

lemma comm_sq_of_comp_mono {C : Type*} [Category C]
    {X Y Z W X' Y' Z' W' : C}
    (f : X ⟶ Y) (h : X ⟶ W) (g : Y ⟶ Z) (i : W ⟶ Z)
    (f' : X' ⟶ Y') (h' : X' ⟶ W') (g' : Y' ⟶ Z') (i' : W' ⟶ Z')
    (mX : X ⟶ X') (mY : Y ⟶ Y') (mW : W ⟶ W') (mZ : Z ⟶ Z')
    (hbot : f' ≫ g' = h' ≫ i')
    (hf : f ≫ mY = mX ≫ f')
    (hh : h ≫ mW = mX ≫ h')
    (hg : g ≫ mZ = mY ≫ g')
    (hi : i ≫ mZ = mW ≫ i')
    [e : Mono mZ]
    : f ≫ g = h ≫ i := by
  apply e.right_cancellation
  calc (f ≫ g) ≫ mZ
    _ = f ≫ mY ≫ g' := by aesop
    _ = (f ≫ mY) ≫ g' := by simp
    _  = (h ≫ mW) ≫ i' := by aesop
    _  = h ≫ mW ≫ i' := by simp
    _  = (h ≫ i) ≫ mZ := by aesop

theorem pi_comp : pi (σ ⋙ A) (pre A σ ⋙ B) = σ ⋙ pi A B := by
  dsimp [pi]
  rw [← Section.functor_comp]
  congr 1
  · symm
    apply sigma_naturality
  · apply NatTrans.hext
    · symm
      apply sigma_naturality
    · rfl
    · intro x
      simp only [Functor.comp_obj, sigma.fstNatTrans, Functor.whiskerLeft_app]
      congr 1
      rw [← Functor.assoc, ι_comp_pre]

end

namespace pi

section

variable {Γ : Type u₂} [Groupoid.{v₂} Γ] {A : Γ ⥤ Grpd.{u₁,u₁}} (B : ∫ A ⥤ Grpd.{u₁,u₁})
  (s : Γ ⥤ PGrpd.{u₁,u₁}) (hs : s ⋙ PGrpd.forgetToGrpd = pi A B)
  {Δ : Type u₃} [Groupoid.{v₃} Δ] (σ : Δ ⥤ Γ)

def strongTrans.app (x) : A.obj x ⟶ (sigma A B).obj x :=
  (PGrpd.objFiber' hs x).toFunctor

@[simp]
lemma strongTrans.app_obj_base (y) (a) :
    ((strongTrans.app B s hs y).obj a).base = a :=
  Functor.congr_obj (PGrpd.objFiber' hs y).comp_eq a

@[simp]
lemma strongTrans.app_map_base (y) {a a'} (f : a ⟶ a') :
    ((strongTrans.app B s hs y).map f).base = eqToHom (by simp) ≫
    f ≫ eqToHom (by simp) :=
  Functor.congr_hom (PGrpd.objFiber' hs y).comp_eq f

def strongTrans.twoCell {x y : Γ} (g : x ⟶ y) :
    A.map (CategoryTheory.inv g) ⋙ strongTrans.app B s hs x ⋙ sigmaMap B g ⟶
  strongTrans.app B s hs y := (PGrpd.mapFiber' hs g).natTrans

lemma strongTrans.twoCell_app_base_aux {x y : Γ} (g : x ⟶ y) (a) :
    base ((A.map (CategoryTheory.inv g) ⋙ app B s hs x ⋙ sigmaMap B g).obj a) =
    base ((app B s hs y).obj a) := by
  change (A.map g).obj ((app B s hs x).obj ((A.map (inv g)).obj a)).base =
    ((app B s hs y).obj a).base
  rw [app_obj_base, app_obj_base]
  simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]

@[simp]
lemma strongTrans.twoCell_app_base {x y : Γ} (g : x ⟶ y) (a) :
    ((strongTrans.twoCell B s hs g).app a).base = eqToHom (twoCell_app_base_aux ..) :=
  (PGrpd.mapFiber' hs g).map_app a

@[simp]
lemma strongTrans.twoCell_id (x) :
    twoCell B s hs (𝟙 x) = eqToHom (by simp; rfl) := by
  have h := congrArg ((Section.ι ((sigma.fstNatTrans A B).app x)).map)
    (PGrpd.mapFiber'_id hs (x := x))
  refine h.trans ?_
  have hobj : ((pi A B).map (𝟙 x)).obj (PGrpd.objFiber' hs x) = PGrpd.objFiber' hs x := by
    rw [CategoryTheory.Functor.map_id, Grpd.id_eq_id]
    rfl
  exact (eqToHom_map (Section.ι ((sigma.fstNatTrans A B).app x)) hobj).trans (by rfl)

lemma strongTrans.pi_map_map {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    (((pi A B).map g).map (PGrpd.mapFiber' hs f)).natTrans =
    Functor.whiskerLeft (A.map (CategoryTheory.inv g))
    (Functor.whiskerRight (twoCell B s hs f) (sigmaMap B g)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma strongTrans.twoCell_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    twoCell B s hs (f ≫ g) = eqToHom (by
      simp [← Grpd.comp_eq_comp, sigmaMap_comp]) ≫
    Functor.whiskerLeft (A.map (CategoryTheory.inv g))
      (Functor.whiskerRight (twoCell B s hs f) (sigmaMap B g)) ≫
    twoCell B s hs g := by
  ext a
  have h := congrArg (fun k => k.natTrans.app a) (PGrpd.mapFiber'_comp' hs f g)
  refine h.trans ?_
  have heq : ∀ {u v : Section ((sigma.fstNatTrans A B).app z)} (huv : u = v)
      (α : v ⟶ PGrpd.objFiber' hs z),
      (eqToHom huv ≫ α).natTrans.app a =
      eqToHom (congrArg (fun w => w.toFunctor.obj a) huv) ≫ α.natTrans.app a := by
    rintro _ _ rfl _; simp
  exact (heq _ _).trans (by
    simp only [NatTrans.comp_app, eqToHom_app]
    rfl)

lemma strongTrans.app_comp_fstNatTrans_app (x : Γ) :
    strongTrans.app B s hs x ⋙ (sigma.fstNatTrans A B).app x = 𝟭 ↑(A.obj x) :=
  (PGrpd.objFiber' hs x).comp_eq

lemma strongTrans.app_map_twoCell_app {x y : Γ} (f : x ⟶ y) (a : A.obj y) :
    ((sigma.fstNatTrans A B).app y).map ((strongTrans.twoCell B s hs f).app a) =
    eqToHom (by
      change base ((A.map (inv f) ⋙ app B s hs x ⋙ sigmaMap B f).obj a) =
        base ((app B s hs y).obj a)
      exact twoCell_app_base_aux B s hs f a) :=
  strongTrans.twoCell_app_base B s hs f a

def mapStrongTrans : ∫ A ⥤ ∫ sigma A B :=
  Section.mapStrongTrans (strongTrans.app B s hs) (strongTrans.twoCell B s hs)
    (strongTrans.twoCell_id B s hs) (strongTrans.twoCell_comp B s hs)

@[simp]
lemma mapStrongTrans_obj_base (x) : ((mapStrongTrans B s hs).obj x).base = x.base :=
  rfl

-- NOTE: `mapStrongTrans_obj_fiber_base` and `mapStrongTrans_obj_fiber_fiber` preferred over this
lemma mapStrongTrans_obj_fiber (x) : ((mapStrongTrans B s hs).obj x).fiber =
    (strongTrans.app B s hs x.base).obj x.fiber :=
  rfl

@[simp]
lemma mapStrongTrans_obj_fiber_base (x) : ((mapStrongTrans B s hs).obj x).fiber.base =
    x.fiber :=
  strongTrans.app_obj_base B s hs x.base x.fiber

@[simp]
lemma mapStrongTrans_obj_fiber_fiber (x) : ((mapStrongTrans B s hs).obj x).fiber.fiber =
    ((strongTrans.app B s hs x.base).obj x.fiber).fiber :=
  rfl

@[simp]
lemma mapStrongTrans_map_base {x y} (f : x ⟶ y) : ((mapStrongTrans B s hs).map f).base =
    f.base :=
  rfl

lemma mapStrongTrans_map_fiber {x y} (f : x ⟶ y) : ((mapStrongTrans B s hs).map f).fiber =
    eqToHom (by
      have h := Section.mapOfTwoCell_aux (A := A) f.base x.fiber
      exact congrArg (fun k => (sigmaMap B f.base).obj ((strongTrans.app B s hs x.base).obj k))
        h.symm) ≫
    (strongTrans.twoCell B s hs f.base).app ((A.map f.base).obj x.fiber) ≫
    (strongTrans.app B s hs y.base).map f.fiber :=
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma mapStrongTrans_map_fiber_base {x y} (f : x ⟶ y) :
    ((mapStrongTrans B s hs).map f).fiber.base =
    eqToHom (by
      change ((sigmaMap B f.base).obj ((strongTrans.app B s hs x.base).obj x.fiber)).base =
        (A.map f.base).obj x.fiber
      rw [sigmaMap_obj_base, strongTrans.app_obj_base]) ≫
    f.fiber ≫ eqToHom (strongTrans.app_obj_base B s hs y.base y.fiber).symm := by
  rw [mapStrongTrans_map_fiber, comp_base, comp_base, base_eqToHom, strongTrans.twoCell_app_base]
  simp

/--  Let `Γ` be a category.
For any pair of functors `A : Γ ⥤ Grpd` and `B : ∫(A) ⥤ Grpd`,
and any "term of pi", meaning a functor `f : Γ ⥤ PGrpd`
satisfying `f ⋙ forgetToGrpd = pi A B : Γ ⥤ Grpd`,
there is a "term of `B`" `inversion : Γ ⥤ PGrpd` such that `inversion ⋙ forgetToGrpd = B`. -/
@[simps!]
def inversion : ∫(A) ⥤ PGrpd := mapStrongTrans B s hs ⋙ (sigma.assoc B).inv ⋙ toPGrpd B

lemma mapStrongTrans_comp_map_fstNatTrans :
    mapStrongTrans B s hs ⋙ map (sigma.fstNatTrans A B) = 𝟭 _ :=
  Section.mapStrongTrans_comp_map_self (sigma.fstNatTrans A B)
    (strongTrans.app B s hs) (strongTrans.twoCell B s hs)
    (strongTrans.twoCell_id B s hs) (strongTrans.twoCell_comp B s hs)
    (strongTrans.app_comp_fstNatTrans_app B s hs)
    (fun f a => strongTrans.app_map_twoCell_app B s hs f a)

@[simp]
lemma inversion_comp_forgetToGrpd : inversion B s hs ⋙ PGrpd.forgetToGrpd = B := by
  simp only [inversion, Functor.assoc, toPGrpd_forgetToGrpd]
  conv => left; right; rw [← Functor.assoc, ← sigma.map_fstNatTrans_eq]
  simp [← Functor.assoc, mapStrongTrans_comp_map_fstNatTrans]

-- NOTE: this is not as general as the `mapStrongTrans` simp lemmas
set_option backward.isDefEq.respectTransparency false in
lemma mapStrongTrans_map_ι_map_fiber_fiber_heq {x : Γ} {a b : A.obj x} (h : a ⟶ b) :
    ((mapStrongTrans B s hs).map ((ι A x).map h)).fiber.fiber ≍
    ((strongTrans.app B s hs x).map h).fiber := by
  rw! [mapStrongTrans_map_fiber B s hs]
  apply (fiber_eqToHom_comp_heq ..).trans
  congr 1
  · simp
  · conv => left; right; rw [ι_map_fiber, Functor.map_comp, eqToHom_map]
    rw! (castMode := .all) [ι_obj_base]
    simp only [mapStrongTrans_obj_base, ι_obj_base, ι_map_base, sigma_obj, ι_obj_fiber,
      Functor.comp_obj, strongTrans.twoCell_id, eqToHom_app, eqToHom_trans_assoc]
    apply HEq.trans (eqToHom_comp_heq ..)
    rfl

set_option backward.isDefEq.respectTransparency false in
lemma ι_comp_inversion {x} : ι A x ⋙ inversion B s hs =
    strongTrans.app B s hs x ⋙ toPGrpd (ι A x ⋙ B) := by
  apply PGrpd.Functor.hext
  · simp only [Functor.assoc, inversion_comp_forgetToGrpd]
    erw [toPGrpd_forgetToGrpd, ← Functor.assoc, strongTrans.app_comp_fstNatTrans_app,
      Functor.id_comp]
  · intro a
    simp only [Functor.comp_obj, inversion_obj_base, inversion_obj_fiber, ι_obj_base, sigma_obj,
      toPGrpd_obj_base, toPGrpd_obj_fiber, heq_eq_eq]
    rw! (castMode := .all) [mapStrongTrans_obj_fiber]
    simp
  · intro a b h
    simp only [Functor.comp_obj, inversion_obj_base, Functor.comp_map, inversion_map_base,
      inversion_obj_fiber, ι_obj_base, inversion_map_fiber, ι_map_base, sigma_obj, toPGrpd_obj_base,
      toPGrpd_map_base, toPGrpd_obj_fiber, toPGrpd_map_fiber, eqToHom_comp_heq_iff]
    apply mapStrongTrans_map_ι_map_fiber_fiber_heq

end

section

variable {Γ : Type u₂} [Groupoid.{v₂} Γ] (A : Γ ⥤ Grpd.{u₁,u₁}) (β : ∫(A) ⥤ PGrpd.{u₁,u₁})

section
variable (x : Γ)

def lamObjFiberObj : A.obj x ⥤ sigmaObj (β ⋙ PGrpd.forgetToGrpd) x :=
  sec (ι A x ⋙ β ⋙ PGrpd.forgetToGrpd) (ι A x ⋙ β) rfl

@[simp] lemma lamObjFiberObj_obj_base (a) : ((lamObjFiberObj A β x).obj a).base = a := by
  simp [lamObjFiberObj]

@[simp] lemma lamObjFiberObj_obj_fiber (a) : ((lamObjFiberObj A β x).obj a).fiber
    = PGrpd.objFiber (ι A x ⋙ β) a := by
  simp [lamObjFiberObj]

@[simp] lemma lamObjFiberObj_map_base {a a'} (h: a ⟶ a'):
    ((lamObjFiberObj A β x).map h).base = h := by
  simp [lamObjFiberObj]

@[simp] lemma lamObjFiberObj_map_fiber {a a'} (h: a ⟶ a'):
    ((lamObjFiberObj A β x).map h).fiber = PGrpd.mapFiber (ι A x ⋙ β) h := by
  simp [lamObjFiberObj]
  rfl

def lamObjFiber : Grpd.of ((pi _ (β ⋙ PGrpd.forgetToGrpd)).obj x) :=
  ⟨lamObjFiberObj A β x, rfl⟩

@[simp] lemma lamObjFiber_obj_obj : (lamObjFiber A β x).toFunctor = lamObjFiberObj A β x :=
  rfl

lemma lamObjFiber_hext {A' : Γ ⥤ Grpd.{u₁,u₁}} (hA : A ≍ A') {β' : ∫ A' ⥤ PGrpd.{u₁,u₁}}
    (hβ : β ≍ β') (x' : Γ) (hx : x ≍ x') :
    lamObjFiber A β x ≍ lamObjFiber A' β' x' := by
  aesop

end

section
variable {x y : Γ} (f : x ⟶ y)

open CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false in
def lamObjFiberObjCompSigMap.app (a : A.obj x) :
    (lamObjFiberObj A β x ⋙ sigmaMap (β ⋙ PGrpd.forgetToGrpd) f).obj a ⟶
    (A.map f ⋙ lamObjFiberObj A β y).obj a :=
  homMk (𝟙 _) (eqToHom (by simp; rfl) ≫ (β.map ((ιNatTrans f).app a)).fiber)

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma lamObjFiberObjCompSigMap.app_base (a : A.obj x) : (app A β f a).base = 𝟙 _ := by
  simp [app]

set_option backward.isDefEq.respectTransparency false in
lemma lamObjFiberObjCompSigMap.app_fiber_eq (a : A.obj x) : (app A β f a).fiber =
    eqToHom (by simp; rfl) ≫ (β.map ((ιNatTrans f).app a)).fiber := by
  simp [app]

set_option backward.isDefEq.respectTransparency false in
lemma lamObjFiberObjCompSigMap.app_fiber_heq (a : A.obj x) : (app A β f a).fiber ≍
    (β.map ((ιNatTrans f).app a)).fiber := by
  simp [app]

set_option backward.isDefEq.respectTransparency false in
lemma lamObjFiberObjCompSigMap.naturality {x y : Γ} (f : x ⟶ y) {a1 a2 : A.obj x} (h : a1 ⟶ a2) :
    (lamObjFiberObj A β x ⋙ sigmaMap (β ⋙ PGrpd.forgetToGrpd) f).map h
    ≫ lamObjFiberObjCompSigMap.app A β f a2 =
    lamObjFiberObjCompSigMap.app A β f a1
    ≫ (A.map f ⋙ lamObjFiberObj A β y).map h := by
  apply Hom.hext
  · simp [sigmaObj]
  · have β_ιNatTrans_naturality : β.map ((ι A x).map h) ≫ β.map ((ιNatTrans f).app a2)
        = β.map ((ιNatTrans f).app a1) ≫ β.map ((A.map f ⋙ ι A y).map h) := by
      simp [← Functor.map_comp, (ιNatTrans f).naturality h]
    have h_naturality : (β.map ((ιNatTrans f).app a2)).base.map (β.map ((ι A x).map h)).fiber
        ≫ (β.map ((ιNatTrans f).app a2)).fiber ≍
        (β.map ((ι A y).map ((A.map f).map h))).base.map (β.map ((ιNatTrans f).app a1)).fiber
        ≫ (β.map ((ι A y).map ((A.map f).map h))).fiber := by
      simpa [← heq_eq_eq, Grpd.forgetToCat, Functor.comp_obj] using
        Grothendieck.Hom.congr β_ιNatTrans_naturality
    simp only [sigmaObj, Grpd.coe_of, comp_obj, sigmaMap_obj_base,
      Functor.comp_map, comp_base, sigmaMap_map_base, sigmaMap_obj_fiber, comp_fiber,
      sigmaMap_map_fiber, lamObjFiberObj_map_fiber, map_comp, eqToHom_map, app_fiber_eq,
       Category.assoc, eqToHom_trans_assoc, heq_eqToHom_comp_iff, eqToHom_comp_heq_iff]
    rw [← Category.assoc]
    apply HEq.trans _ h_naturality
    apply heq_comp _ rfl rfl _ HEq.rfl
    · aesop_cat
    · simp only [← Functor.comp_map, ← Grpd.comp_eq_comp, comp_eqToHom_heq_iff]
      congr 3
      aesop_cat

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma lamObjFiberObjCompSigMap.app_id (a) : lamObjFiberObjCompSigMap.app A β (𝟙 x) a
    = eqToHom (by simp) := by
  apply Hom.hext
  · rw [base_eqToHom]
    simp
  · simp [app]
    rw! (castMode := .all) [ιNatTrans_id_app, fiber_eqToHom]
    simp [Grothendieck.Hom.congr (eqToHom_map β _), Functor.Grothendieck.fiber_eqToHom,
      eqToHom_trans]
    apply (eqToHom_heq_id_cod _ _ _).trans (eqToHom_heq_id_cod _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
lemma lamObjFiberObjCompSigMap.app_comp {x y z : Γ} (f : x ⟶ y) (g : y ⟶ z) (a) :
    app A β (f ≫ g) a
    = eqToHom (by simp)
    ≫ (sigmaMap (β ⋙ PGrpd.forgetToGrpd) g).map (app A β f a)
    ≫ app A β g ((A.map f).obj a) ≫ eqToHom (by simp) := by
  fapply Hom.hext
  · simp only [Grpd.forgetToCat.eq_1, sigmaObj, Grpd.coe_of, comp_obj, sigmaMap_obj_base, app_base,
    comp_base, base_eqToHom, sigmaMap_map_base, map_id, lamObjFiberObj_obj_base, map_comp,
    Grpd.comp_eq_comp, eqToHom_naturality, Category.comp_id, eqToHom_trans, eqToHom_refl]
  · have : (β.map ((ιNatTrans (f ≫ g)).app a)) = β.map ((ιNatTrans f).app a)
      ≫ β.map ((ιNatTrans g).app ((A.map f).obj a))
      ≫ eqToHom (by simp) := by
      simp [ιNatTrans_comp_app]
    simp only [Grpd.forgetToCat.eq_1, sigmaObj, Grpd.coe_of, comp_obj, sigmaMap_obj_base, app,
      Functor.comp_map, PGrpd.forgetToGrpd_map, sigmaMap_obj_fiber, Cat.of_α, id_eq, homMk_base,
      homMk_fiber, Grothendieck.Hom.congr this, Grothendieck.Hom.comp_base, Grpd.comp_eq_comp,
      Grothendieck.Hom.comp_fiber, eqToHom_refl, Functor.Grothendieck.fiber_eqToHom,
      Category.id_comp, eqToHom_trans_assoc, comp_base, sigmaMap_map_base, comp_fiber,
      fiber_eqToHom, eqToHom_map, sigmaMap_map_fiber, map_comp, Category.assoc,
      heq_eqToHom_comp_iff, eqToHom_comp_heq_iff]
    have : ((ιNatTrans g).app ((A.map f).obj a)) = homMk g (𝟙 _) := by
      apply Hom.ext _ _ (by simp) (by aesop_cat)
    rw! (castMode := .all) [Category.id_comp, base_eqToHom, eqToHom_map, eqToHom_map,
      Functor.Grothendieck.base_eqToHom, ιNatTrans_app_base, this]
    aesop_cat

def lamObjFiberObjCompSigMap :
    lamObjFiberObj A β x ⋙ sigmaMap (β ⋙ PGrpd.forgetToGrpd) f ⟶
    A.map f ⋙ lamObjFiberObj A β y where
  app := lamObjFiberObjCompSigMap.app A β f
  naturality _ _ h := lamObjFiberObjCompSigMap.naturality A β f h

@[simp] lemma lamObjFiberObjCompSigMap_id (x : Γ) : lamObjFiberObjCompSigMap A β (𝟙 x) =
    eqToHom (by simp [sigmaMap_id]) := by
  ext a
  simp [lamObjFiberObjCompSigMap]

lemma lamObjFiberObjCompSigMap_comp {x y z : Γ} (f : x ⟶ y) (g : y ⟶ z) :
    lamObjFiberObjCompSigMap A β (f ≫ g) =
    eqToHom (by rw [sigmaMap_comp]; rfl)
    ≫ whiskerRight (lamObjFiberObjCompSigMap A β f) (sigmaMap (β ⋙ PGrpd.forgetToGrpd) g)
    ≫ whiskerLeft (A.map f) (lamObjFiberObjCompSigMap A β g)
    ≫ eqToHom (by rw [Functor.map_comp, Grpd.comp_eq_comp, Functor.assoc]) := by
  ext a
  simp [lamObjFiberObjCompSigMap, lamObjFiberObjCompSigMap.app_comp]

def whiskerLeftInvLamObjObjSigMap :
    A.map (CategoryTheory.inv f) ⋙ lamObjFiberObj A β x ⋙ sigmaMap (β ⋙ PGrpd.forgetToGrpd) f ⟶
    lamObjFiberObj A β y :=
  whiskerLeft (A.map (CategoryTheory.inv f)) (lamObjFiberObjCompSigMap A β f)
  ≫ eqToHom (by simp [← Grpd.comp_eq_comp])

@[simp] lemma whiskerLeftInvLamObjObjSigMap_id (x : Γ) :
    whiskerLeftInvLamObjObjSigMap A β (𝟙 x) = eqToHom (by simp [sigmaMap_id]) := by
  simp [whiskerLeftInvLamObjObjSigMap]

attribute [local simp] Functor.assoc in
lemma whiskerLeftInvLamObjObjSimgaMap_comp_aux {A A' B B' C C' : Type*}
    [Category A] [Category A'] [Category B] [Category B'] [Category C] [Category C']
    (F : Functor.Iso A B) (G : Functor.Iso B C) (lamA : A ⥤ A') (lamB : B ⥤ B') (lamC : C ⥤ C')
    (F' : A' ⥤ B') (G' : B' ⥤ C')
    (lamF : lamA ⋙ F' ⟶ F.hom ⋙ lamB) (lamG : lamB ⋙ G' ⟶ G.hom ⋙ lamC)
    (H1 : A ⥤ C') (e1 : H1 = _) (H2 : A ⥤ C') (e2 : F.hom ⋙ G.hom ⋙ lamC = H2) :
    whiskerLeft (G.inv ⋙ F.inv)
      (eqToHom e1 ≫ whiskerRight lamF G' ≫ whiskerLeft F.hom lamG ≫ eqToHom e2) =
    eqToHom (by aesop) ≫
      whiskerRight (whiskerLeft G.inv (whiskerLeft F.inv lamF ≫ eqToHom (by simp))) G' ≫
      whiskerLeft G.inv lamG ≫
      eqToHom (by aesop) :=
  calc _
    _ = eqToHom (by aesop) ≫
      (G.inv ⋙ F.inv).whiskerLeft (whiskerRight lamF G') ≫
      (G.inv ⋙ F.inv ⋙ F.hom).whiskerLeft lamG ≫
      eqToHom (by aesop) := by aesop
    _ = (eqToHom (by aesop)) ≫
      whiskerLeft (G.inv ⋙ F.inv) (whiskerRight lamF G') ≫
      eqToHom (by simp) ≫
      whiskerLeft G.inv lamG ≫
      eqToHom (by aesop) := by
        congr 2
        simp only [Functor.assoc, ← heq_eq_eq, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
          comp_eqToHom_heq_iff]
        rw! (castMode := .all) [F.inv_hom_id, Functor.comp_id]
        simp
    _ = eqToHom (by aesop) ≫
      whiskerRight (whiskerLeft G.inv (whiskerLeft F.inv lamF ≫ eqToHom (by simp))) G' ≫
      whiskerLeft G.inv lamG ≫
      eqToHom (by aesop) := by aesop_cat

set_option backward.isDefEq.respectTransparency false in
lemma whiskerLeftInvLamObjObjSigMap_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    whiskerLeftInvLamObjObjSigMap A β (f ≫ g)
    = eqToHom (by simp [Functor.assoc, sigmaMap_comp])
    ≫ whiskerRight (whiskerLeft (A.map (CategoryTheory.inv g))
      (whiskerLeftInvLamObjObjSigMap A β f)) (sigmaMap (β ⋙ PGrpd.forgetToGrpd) g)
    ≫ whiskerLeftInvLamObjObjSigMap A β g := by
  simp only [whiskerLeftInvLamObjObjSigMap, lamObjFiberObjCompSigMap_comp]
  have hAfg : A.map (CategoryTheory.inv (f ≫ g)) = (Grpd.Functor.iso A g).inv ≫
    (Grpd.Functor.iso A f).inv := by simp [Grpd.Functor.iso]
  rw! (castMode := .all) [hAfg]
  erw [whiskerLeftInvLamObjObjSimgaMap_comp_aux (Grpd.Functor.iso A f) (Grpd.Functor.iso A g)
    _ _ _ (sigmaMap (β ⋙ PGrpd.forgetToGrpd) f) (sigmaMap (β ⋙ PGrpd.forgetToGrpd) g)]
  simp only [Category.assoc, eqToHom_trans, Grpd.Functor.iso_hom, Grpd.Functor.iso_inv]

set_option backward.isDefEq.respectTransparency false in
def lamMapFiber :
    ((pi A (β ⋙ PGrpd.forgetToGrpd)).map f).obj (lamObjFiber A β x) ⟶ lamObjFiber A β y :=
  ⟨whiskerLeftInvLamObjObjSigMap A β f, fun a => by
    dsimp only [sigma.fstNatTrans_app, whiskerLeftInvLamObjObjSigMap]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app,
      Functor.Groupoidal.forget_map]
    change Hom.base (lamObjFiberObjCompSigMap.app A β f ((A.map (inv f)).obj a) ≫
      eqToHom _) = _
    rw [comp_base, lamObjFiberObjCompSigMap.app_base, base_eqToHom, Category.id_comp]⟩

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma lamMapFiber_id (x : Γ) : lamMapFiber A β (𝟙 x) = eqToHom (by simp) := by
  apply SectionHom.ext
  have h := eqToHom_map (Section.ι ((sigma.fstNatTrans A (β ⋙ PGrpd.forgetToGrpd)).app x))
    (by simp : ((pi A (β ⋙ PGrpd.forgetToGrpd)).map (𝟙 x)).obj (lamObjFiber A β x) =
      lamObjFiber A β x)
  exact (whiskerLeftInvLamObjObjSigMap_id A β x).trans h.symm

set_option backward.isDefEq.respectTransparency false in
lemma lamMapFiber_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    (lamMapFiber A β (f ≫ g))
    = eqToHom (by
        have h := Functor.congr_obj ((pi A (β ⋙ PGrpd.forgetToGrpd)).map_comp f g)
          (lamObjFiber A β x)
        exact h)
    ≫ (((pi A (β ⋙ PGrpd.forgetToGrpd)).map g).map ((lamMapFiber A β) f))
    ≫ (lamMapFiber A β g) := by
  apply SectionHom.ext
  have heq := eqToHom_map (Section.ι ((sigma.fstNatTrans A (β ⋙ PGrpd.forgetToGrpd)).app z))
    (Functor.congr_obj ((pi A (β ⋙ PGrpd.forgetToGrpd)).map_comp f g) (lamObjFiber A β x))
  exact (whiskerLeftInvLamObjObjSigMap_comp A β f g).trans (by
    rw [← heq]
    rfl)

def lam : Γ ⥤ PGrpd.{u₁,u₁} :=
  PGrpd.functorTo
  (pi A (β ⋙ PGrpd.forgetToGrpd))
  (lamObjFiber A β)
  (lamMapFiber A β)
  (lamMapFiber_id A β)
  (lamMapFiber_comp A β)

@[simp]
lemma lam_obj_base (x) : ((lam A β).obj x).base = (pi _ (β ⋙ PGrpd.forgetToGrpd)).obj x := rfl

@[simp]
lemma lam_obj_fib (x) : ((lam A β).obj x).fiber = lamObjFiber A β x :=
  rfl

@[simp]
lemma lam_map_base {x y} (f : x ⟶ y) : ((lam A β).map f).base =
    (pi A (β ⋙ PGrpd.forgetToGrpd)).map f :=
  rfl

@[simp]
lemma lam_map_fib {x y} (f : x ⟶ y) : ((lam A β).map f).fiber = lamMapFiber A β f :=
  rfl

lemma lam_comp_forgetToGrpd : lam A β ⋙ PGrpd.forgetToGrpd = pi A (β ⋙ PGrpd.forgetToGrpd) :=
  rfl

variable {Δ : Type u₃} [Groupoid.{v₃} Δ] (σ : Δ ⥤ Γ)

lemma lam_comp_aux (x) :
    ι A (σ.obj x) ⋙ β ⋙ PGrpd.forgetToGrpd = ι (σ ⋙ A) x ⋙ pre A σ ⋙ β ⋙ PGrpd.forgetToGrpd := by
  simp [← Functor.assoc, ← ι_comp_pre]

set_option backward.isDefEq.respectTransparency false in
lemma lamObjFiberObj_naturality (x) :
    lamObjFiberObj A β (σ.obj x) ≍ lamObjFiberObj (σ ⋙ A) (pre A σ ⋙ β) x := by
  simp only [lamObjFiberObj, ← ι_comp_pre, comp_obj, Functor.assoc]
  congr!

lemma naturality_forget_heq_forget (x) :
    @Groupoidal.forget (A.obj (σ.obj x)) _ (ι A (σ.obj x) ⋙ β ⋙ PGrpd.forgetToGrpd) ≍
    @Groupoidal.forget (A.obj (σ.obj x)) _ (ι (σ ⋙ A) x ⋙ (pre A σ ⋙ β) ⋙ PGrpd.forgetToGrpd) := by
  congr 1 -- NOTE: this could maybe be avoided by making an hext lemma for Grothendieck.forget
  rw [← Functor.assoc, ← ι_comp_pre]
  simp [Functor.assoc]

theorem lamObjFiber_naturality (x : Δ) : lamObjFiber A β (σ.obj x) ≍
    lamObjFiber (σ ⋙ A) (pre A σ ⋙ β) x := by
  apply Section.obj_hext
  · simp [sigmaObj_naturality, Functor.assoc]
  · simp
  · simp only [sigma_obj, sigma.fstNatTrans_app, comp_obj]
    apply naturality_forget_heq_forget
  · simp only [sigma_obj, sigma.fstNatTrans_app, lamObjFiber_obj_obj, comp_obj]
    apply lamObjFiberObj_naturality

set_option backward.isDefEq.respectTransparency false in
lemma lamObjFiberObjCompSigMap.app_naturality {x y} (f : x ⟶ y) (a) :
    lamObjFiberObjCompSigMap.app A β (σ.map f) a ≍
    lamObjFiberObjCompSigMap.app (σ ⋙ A) (pre A σ ⋙ β) f a := by
  apply Hom.hext'
  any_goals apply Grpd.Functor.hcongr_obj
  any_goals apply Grpd.comp_hcongr
  any_goals simp only [comp_obj, Functor.comp_map, heq_eq_eq]
  any_goals apply sigmaObj_naturality
  any_goals apply lam_comp_aux
  any_goals apply sigmaMap_naturality_heq
  any_goals apply lamObjFiberObj_naturality
  any_goals simp [app]; rfl

lemma lamObjFiberObjCompSigMap_naturality {x y} (f : x ⟶ y) :
    lamObjFiberObjCompSigMap A β (σ.map f) ≍
    lamObjFiberObjCompSigMap (σ ⋙ A) (pre A σ ⋙ β) f := by
  apply Grpd.NatTrans.hext
  any_goals apply Grpd.comp_hcongr
  any_goals simp only [comp_obj, Functor.comp_map, heq_eq_eq, eqToHom_refl]
  any_goals apply sigmaObj_naturality
  any_goals apply lamObjFiberObj_naturality
  · apply sigmaMap_naturality_heq
  · apply lamObjFiberObjCompSigMap.app_naturality

lemma whiskerLeftInvLamObjObjSigMap_naturality_heq {x y} (f : x ⟶ y) :
    whiskerLeftInvLamObjObjSigMap A β (σ.map f) ≍
    whiskerLeftInvLamObjObjSigMap (σ ⋙ A) (pre A σ ⋙ β) f := by
  simp only [whiskerLeftInvLamObjObjSigMap, Functor.comp_map]
  apply HEq.trans (comp_eqToHom_heq _ _)
  apply HEq.trans _ (comp_eqToHom_heq _ _).symm
  rw [Functor.map_inv, Functor.map_inv, Functor.map_inv]
  apply Grpd.whiskerLeft_hcongr_right
  any_goals apply Grpd.comp_hcongr
  any_goals simp only [comp_obj, heq_eq_eq]
  any_goals apply sigmaObj_naturality
  any_goals apply lamObjFiberObj_naturality
  · apply sigmaMap_naturality_heq
  · apply lamObjFiberObjCompSigMap_naturality

set_option backward.isDefEq.respectTransparency false in
lemma lam_comp_map {x y} (f : x ⟶ y) :
    lamMapFiber A β (σ.map f) ≍ lamMapFiber (σ ⋙ A) (pre A σ ⋙ β) f := by
  apply Section.hom_hext'
  · simp [Functor.assoc, sigmaObj_naturality]
  · simp
  · simp [Functor.assoc]
    apply naturality_forget_heq_forget
  · simp only [sigma_obj, sigma.fstNatTrans_app, pi_obj_α, comp_obj, Functor.assoc]
    rw [Functor.congr_obj (Functor.congr_hom (pi_comp A (β ⋙ PGrpd.forgetToGrpd) σ) f)]
    simp only [comp_obj, Functor.comp_map, Grpd.comp_eq_comp, Grpd.eqToHom_obj,
      heq_cast_iff_heq, heq_eq_eq]
    congr 1
    simp only [← heq_eq_eq, heq_cast_iff_heq]
    apply lamObjFiber_naturality
  · apply lamObjFiber_naturality
  · intro k k' hk
    have h := whiskerLeftInvLamObjObjSigMap_naturality_heq A β σ f
    dsimp only [lamMapFiber]
    cases hk
    have happ {C D D' : Grpd.{u₁,u₁}} (hD : D ≍ D')
        {F G : C ⥤ D} {F' G' : C ⥤ D'} (hF : F ≍ F') (hG : G ≍ G')
        {α : F ⟶ G} {α' : F' ⟶ G'} (hα : α ≍ α') (a : C) :
        α.app a ≍ α'.app a := by
      subst hD hF hG hα
      rfl
    apply happ _ _ _ h k
    any_goals apply Grpd.comp_hcongr
    any_goals apply Grpd.comp_hcongr
    any_goals simp only [comp_obj, Functor.comp_map, Functor.map_inv, heq_eq_eq, Functor.assoc]
    any_goals apply sigmaObj_naturality
    any_goals apply lamObjFiberObj_naturality
    any_goals apply sigmaMap_naturality_heq

theorem lam_comp : σ ⋙ lam A β = lam (σ ⋙ A) (pre A σ ⋙ β) := by
  apply PGrpd.Functor.hext
  · simp [Functor.assoc, lam_comp_forgetToGrpd, pi_comp]
  · apply lamObjFiber_naturality
  · apply lam_comp_map

@[simp]
lemma strongTrans.app_lam_obj_base (x : Γ) (a) :
    ((strongTrans.app (β ⋙ PGrpd.forgetToGrpd) (lam A β)
    (lam_comp_forgetToGrpd ..) x).obj a).base = a := by
  simp

@[simp]
lemma strongTrans.app_lam_obj_fiber (x) : ((strongTrans.app (β ⋙ PGrpd.forgetToGrpd) (lam A β)
    (lam_comp_forgetToGrpd ..) x.base).obj x.fiber).fiber = (β.obj x).fiber :=
  rfl

@[simp]
lemma strongTrans.app_lam_map_base {x y : ∫ A} (f : x ⟶ y) :
    ((strongTrans.app (β ⋙ PGrpd.forgetToGrpd) (lam A β)
    (lam_comp_forgetToGrpd ..) y.base).map f.fiber).base =
    f.fiber :=
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma strongTrans.app_lam_map_fiber {x y : ∫ A} (f : x ⟶ y) :
    ((strongTrans.app (β ⋙ PGrpd.forgetToGrpd) (lam A β)
    (lam_comp_forgetToGrpd ..) y.base).map f.fiber).fiber =
    PGrpd.mapFiber (ι A y.base ⋙ β) (Hom.fiber f) := by
  simp [lam, app, PGrpd.objFiber]

set_option backward.isDefEq.respectTransparency false in
lemma strongTrans.twoCell_lam_app {x y : ∫ A} (f : x ⟶ y) :
    ((strongTrans.twoCell (β ⋙ PGrpd.forgetToGrpd) (lam A β) (lam_comp_forgetToGrpd ..)
      (Hom.base f)).app ((A.map (Hom.base f)).obj x.fiber)) =
      homMk (eqToHom (by
        simp only [Functor.map_inv, sigma_obj, comp_obj, sigmaMap_obj_base, app_obj_base]
        simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]))
        (eqToHom (by
        simp only [comp_obj, sigmaMap_obj_base,
          Functor.comp_map, eqToHom_map, Functor.Grothendieck.forget_map,
          Functor.Grothendieck.base_eqToHom, sigmaMap_obj_fiber, Grpd.eqToHom_obj, ← heq_eq_eq,
          cast_heq_iff_heq]
        simp only [← Functor.comp_obj, ← Grpd.comp_eq_comp]
        have h : (A.map (inv f.base)).obj ((A.map f.base).obj x.fiber) = x.fiber := by
          simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]
        have hf : ∀ {a b : A.obj x.base}, a = b →
            (β.map ((ιNatTrans f.base).app a)).base.obj (((ι A x.base ⋙ β).obj a).fiber) ≍
            (β.map ((ιNatTrans f.base).app b)).base.obj (((ι A x.base ⋙ β).obj b).fiber) := by
          intro a b hab
          cases hab
          rfl
        exact hf h) ≫
        (β.map ((ιNatTrans (Hom.base f)).app x.fiber)).fiber) := by
  simp only [lam, comp_obj, twoCell, sigma.fstNatTrans_app,
    PGrpd.objFiber'_rfl, PGrpd.mapFiber'_rfl, sigmaMap_obj_base,
     Functor.comp_map,
    sigmaMap_obj_fiber]
  change (whiskerLeftInvLamObjObjSigMap A β f.base).app ((A.map f.base).obj x.fiber) = _
  simp only [comp_obj, whiskerLeftInvLamObjObjSigMap, lamObjFiberObjCompSigMap, NatTrans.comp_app,
    whiskerLeft_app, lamObjFiberObjCompSigMap.app, sigmaMap_obj_base,
     Functor.comp_map,
    sigmaMap_obj_fiber, eqToHom_app]
  have h : (A.map (CategoryTheory.inv (Hom.base f))).obj ((A.map (Hom.base f)).obj x.fiber) =
      x.fiber := by simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]
  apply eq_of_heq
  apply (comp_eqToHom_heq ..).trans
  have hf : ∀ {a b : A.obj x.base}, a = b →
      lamObjFiberObjCompSigMap.app A β f.base a ≍
      lamObjFiberObjCompSigMap.app A β f.base b := by
    intro a b hab
    cases hab
    rfl
  apply (hf h).trans
  apply Hom.hext' rfl
  · exact heq_of_eq (congrArg
      (lamObjFiberObj A β x.base ⋙ sigmaMap (β ⋙ PGrpd.forgetToGrpd) f.base).obj h).symm
  · rfl
  · simp only [lamObjFiberObjCompSigMap.app, homMk_base]
    exact (eqToHom_heq_id_cod _ _ _).symm
  · simp [lamObjFiberObjCompSigMap.app, eqToHom_comp_heq_iff]

set_option backward.isDefEq.respectTransparency false in
lemma strongTrans.twoCell_lam_app_fiber {x y : ∫ A} (f : x ⟶ y) :
    ((strongTrans.twoCell (β ⋙ PGrpd.forgetToGrpd) (lam A β) (lam_comp_forgetToGrpd ..)
      (Hom.base f)).app ((A.map (Hom.base f)).obj x.fiber)).fiber =
    eqToHom (by
      simp only [comp_obj, sigmaMap_obj_base,
        twoCell_app_base, Functor.comp_map, eqToHom_map, Functor.Grothendieck.forget_map,
        Functor.Grothendieck.base_eqToHom, sigmaMap_obj_fiber]
      simp only [← Functor.comp_obj, ← Grpd.comp_eq_comp]
      apply eq_of_heq
      simp only [Grpd.comp_eq_comp, Functor.comp_obj, Grpd.eqToHom_obj,
         cast_heq_iff_heq]
      have h : (A.map (inv f.base)).obj ((A.map f.base).obj x.fiber) = x.fiber := by
        simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]
      have hf : ∀ {a b : A.obj x.base}, a = b →
          (β.map ((ιNatTrans f.base).app a)).base.obj (((ι A x.base ⋙ β).obj a).fiber) ≍
          (β.map ((ιNatTrans f.base).app b)).base.obj (((ι A x.base ⋙ β).obj b).fiber) := by
        intro a b hab
        cases hab
        rfl
      exact hf h
      ) ≫ (β.map ((ιNatTrans (Hom.base f)).app x.fiber)).fiber := by
  rw! [twoCell_lam_app]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma mapStrongTrans_map_lam_map_fiber_fiber_heq {x y} (f : x ⟶ y) :
    ((mapStrongTrans (β ⋙ PGrpd.forgetToGrpd) (lam A β)
      (lam_comp_forgetToGrpd ..)).map f).fiber.fiber ≍
    (β.map f).fiber := by
  rw [mapStrongTrans_map_fiber]
  apply (fiber_eqToHom_comp_heq ..).trans
  rw [comp_fiber]
  rw [strongTrans.twoCell_lam_app_fiber]
  slice_lhs 2 3 => rw [Functor.map_comp, eqToHom_map]
  rw [strongTrans.app_lam_map_fiber]
  simp only [mapStrongTrans_obj_base, comp_obj,
    sigmaMap_obj_base, Functor.comp_map, sigmaMap_obj_fiber,
    comp_base, strongTrans.app_lam_map_base, Category.assoc, eqToHom_trans_assoc,
    eqToHom_comp_heq_iff]
  simp [← Functor.comp_map, PGrpd.mapFiber]
  have : f = eqToHom (by apply Functor.Groupoidal.ext <;> simp) ≫
      (ιNatTrans (Hom.base f)).app x.fiber ≫ (ι A y.base).map f.fiber ≫
      eqToHom (by apply Functor.Groupoidal.ext <;> simp) := by
    fapply Functor.Groupoidal.Hom.ext
    · simp
    · simp
  have := Functor.congr_map β this
  simp [Functor.Grothendieck.Hom.congr this]
  rw! [Category.comp_id, CategoryTheory.Functor.map_id]
  simp only [Grothendieck.Hom.id_base, Grpd.id_eq_id, eqToHom_refl,
    Category.id_comp, heq_eq_eq]
  erw [Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma inversion_lam : inversion (β ⋙ PGrpd.forgetToGrpd) (lam A β)
    (lam_comp_forgetToGrpd ..) = β := by
  apply PGrpd.Functor.hext
  · simp [inversion_comp_forgetToGrpd]
  · intro x
    simp [mapStrongTrans_obj_fiber]
  · intro x y f
    simp [inversion]
    apply mapStrongTrans_map_lam_map_fiber_fiber_heq

end

section

variable (B : ∫ A ⥤ Grpd) (s : Γ ⥤ PGrpd) (hs : s ⋙ PGrpd.forgetToGrpd = pi A B)

set_option backward.isDefEq.respectTransparency false in
lemma lamObjFiber_obj_obj_inversion_heq (x) :
    (lamObjFiber A (inversion B s hs) x).toFunctor ≍ strongTrans.app B s hs x := by
  dsimp only [lamObjFiber, lamObjFiberObj]
  rw! (castMode := .all) [pi.inversion_comp_forgetToGrpd B s hs]
  simp only [sec_eq_lift]
  refine heq_of_eq (Functor.IsPullback.lift_uniq _ _ _ _ ?_ ?_).symm
  · exact (pi.ι_comp_inversion B s hs).symm
  · exact (PGrpd.objFiber' hs x).comp_eq

lemma lamObjFiber_inversion_heq' (x) :
    lamObjFiber A (pi.inversion B s hs) x ≍ PGrpd.objFiber' hs x := by
  apply pi.obj_hext
  · rfl
  · simp [pi.inversion_comp_forgetToGrpd]
  · apply lamObjFiber_obj_obj_inversion_heq

lemma lamObjFiber_inversion_heq (x) :
    lamObjFiber A (pi.inversion B s hs) x ≍ PGrpd.objFiber s x := by
  refine HEq.trans ?_ (PGrpd.objFiber'_heq hs)
  apply lamObjFiber_inversion_heq'

set_option backward.isDefEq.respectTransparency false in
lemma strongTrans.twoCell_app_inversion {x y} (f : x ⟶ y) (a) :
    (strongTrans.twoCell B s hs f).app ((A.map f).obj ((A.map (CategoryTheory.inv f)).obj a)) =
    eqToHom (by simp only [← Functor.comp_obj]; simp [← Grpd.comp_eq_comp]) ≫
    (strongTrans.twoCell B s hs f).app a ≫
    eqToHom (by simp only [← Functor.comp_obj]; simp [← Grpd.comp_eq_comp]) := by
  simp only [twoCell]
  have h : ((A.map f).obj ((A.map (CategoryTheory.inv f)).obj a)) = a := by
    simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]
  apply (NatTrans.congr _ h).trans
  simp

lemma mapStrongTrans_obj_inversion_fiber {x y} (f : x ⟶ y) (a) :
    ((mapStrongTrans B s hs).obj
      ((A.map f ⋙ ι A y).obj ((A.map (CategoryTheory.inv f)).obj a))).fiber =
    (strongTrans.app B s hs y).obj a := by
  simp only [Functor.comp_obj, mapStrongTrans_obj_base, ι_obj_base, sigma_obj,
    mapStrongTrans_obj_fiber, ι_obj_fiber, Functor.map_inv]
  simp [← Functor.comp_obj, ← Grpd.comp_eq_comp]

set_option backward.isDefEq.respectTransparency false in
lemma mapStrongTrans_map_inversion_fiber {x y} (f : x ⟶ y) (a) :
    ((mapStrongTrans B s hs).map ((ιNatTrans f).app ((A.map (CategoryTheory.inv f)).obj a))).fiber =
    (strongTrans.twoCell B s hs f).app a ≫
    eqToHom (mapStrongTrans_obj_inversion_fiber A B s hs f a).symm := by
  have h : (ιNatTrans f).app ((A.map (CategoryTheory.inv f)).obj a) =
      homMk f (𝟙 _) := by
    fapply Functor.Groupoidal.Hom.ext
    · simp
    · simp; rfl
  rw! (castMode := .all) [h]
  simp [mapStrongTrans_map_fiber B s hs, strongTrans.twoCell_app_inversion]

set_option backward.isDefEq.respectTransparency false in
lemma lamObjFiberObjCompSigMap_app_inversion {x y} (f : x ⟶ y) (a) :
    lamObjFiberObjCompSigMap.app A (inversion B s hs) f ((A.map (CategoryTheory.inv f)).obj a) ≍
    (strongTrans.twoCell B s hs f).app a := by
  have h := mapStrongTrans_map_inversion_fiber A B s hs f a
  simp [← heq_eq_eq] at h
  apply HEq.trans _ h
  fapply Functor.Groupoidal.Hom.hext'
  · simp
  · simp only [Functor.map_inv, Functor.comp_obj, mapStrongTrans_obj_base, ι_obj_base, sigma_obj,
      mapStrongTrans_map_base, Functor.Groupoidal.ιNatTrans_app_base, sigma_map]
    apply Grpd.Functor.hcongr_obj
    · rw [inversion_comp_forgetToGrpd]
    · rw [inversion_comp_forgetToGrpd]
    · rw [inversion_comp_forgetToGrpd]
    · rw [Functor.map_inv]
      simp only [mapStrongTrans_obj_fiber, ι_obj_base, sigma_obj, ι_obj_fiber]
      apply Grpd.Functor.hcongr_obj rfl _ _ HEq.rfl
      · simp [inversion_comp_forgetToGrpd]
      · apply lamObjFiber_obj_obj_inversion_heq
  · simp only [Functor.map_inv, Functor.comp_obj, mapStrongTrans_obj_base, ι_obj_base,
      mapStrongTrans_obj_fiber, sigma_obj, ι_obj_fiber]
    apply Grpd.Functor.hcongr_obj
    · rfl
    · simp
    · apply lamObjFiber_obj_obj_inversion_heq
    · simp
  · rw [mapStrongTrans_map_fiber_base]
    simp only [mapStrongTrans_map_base, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    rw [lamObjFiberObjCompSigMap.app_base, Functor.Groupoidal.ιNatTrans_app_fiber]
    have hid : ∀ {a₁ b₁ : A.obj y} (hab : a₁ = b₁),
        (𝟙 a₁ : a₁ ⟶ a₁) ≍ (𝟙 b₁ : b₁ ⟶ b₁) := by rintro _ _ rfl; rfl
    exact hid (by simp [lamObjFiberObj_obj_base])
  · apply (lamObjFiberObjCompSigMap.app_fiber_heq ..).trans
    simp [inversion]

lemma whiskerLeftInvLamObjObjSigMap_inversion_app {x y} (f : x ⟶ y) (a) :
    (whiskerLeftInvLamObjObjSigMap A (inversion B s hs) f).app a ≍
    (strongTrans.twoCell B s hs f).app a := by
  simp [whiskerLeftInvLamObjObjSigMap, lamObjFiberObjCompSigMap]
  have h := Functor.congr_obj (((pi A B).map f).obj (PGrpd.objFiber' hs x)).comp_eq a
  simp only [sigma_obj, sigma.fstNatTrans_app, pi_obj_α, Functor.comp_obj,
    Functor.Groupoidal.forget_obj, Functor.id_obj] at h
  exact (comp_eqToHom_heq ..).trans (lamObjFiberObjCompSigMap_app_inversion ..)

set_option backward.isDefEq.respectTransparency false in
lemma lamMapFiber_inversion_heq {x y} (f : x ⟶ y) :
    lamMapFiber A (pi.inversion B s hs) f ≍ PGrpd.mapFiber s f := by
  refine HEq.trans ?_ (PGrpd.mapFiber'_heq hs f)
  apply Section.hom_hext'
  · rw [inversion_comp_forgetToGrpd]
  · rfl
  · rw [inversion_comp_forgetToGrpd]
  · rw! (castMode := .all) [inversion_comp_forgetToGrpd]
    congr 1
    rw! [lamObjFiber_inversion_heq, PGrpd.objFiber'_heq]
    simp only [pi_obj_α, Functor.Grothendieck.forget_obj, Grpd.coe_of, ← heq_eq_eq,
      heq_cast_iff_heq, eqRec_heq_iff, cast_heq_iff_heq]
    rfl
  · apply lamObjFiber_inversion_heq'
  · intro a a' ha
    subst ha
    simp only [sigma_obj, sigma.fstNatTrans_app, pi_obj_α, Set.mem_ofPred_eq,
      lamMapFiber]
    exact whiskerLeftInvLamObjObjSigMap_inversion_app A B s hs f a

lemma lam_inversion : lam A (inversion B s hs) = s := by
  apply PGrpd.Functor.hext -- TODO: rename to PGrpd.ToFunctor.hext
  · rw [lam_comp_forgetToGrpd, inversion_comp_forgetToGrpd, hs]
  · apply lamObjFiber_inversion_heq
  · apply lamMapFiber_inversion_heq

lemma inversion_comp {Δ : Type u} [Groupoid.{v} Δ] {σ : Δ ⥤ Γ} :
    inversion (A := σ ⋙ A) (pre _ σ ⋙ B) (σ ⋙ s) (by rw [Functor.assoc, hs, ← pi_comp]) =
    pre _ σ ⋙ inversion B s hs := by
  rw [← inversion_lam (σ ⋙ A) (pre A σ ⋙ inversion B s hs)]
  congr 1
  · simp [Functor.assoc]
  · rw [← lam_comp, lam_inversion]

end

end

namespace Over

variable {Γ : Type u} {Δ : Type u} [Groupoid.{v} Γ] [Groupoid.{v} Δ] {σ : Δ ⥤ Γ}
  {A : Γ ⥤ Grpd.{u₁,u₁}} (B : ∫ A ⥤ Grpd.{u₁,u₁})

/-- lifts of `σ : Δ ⥤ Γ` along `forget : ∫ pi A B ⥤ Γ`
biject (since the Grothendieck construction is a pullback) with
lifts of `pi (σ ⋙ A) (pre A σ ⋙ B) : Δ ⥤ Grpd` along `forgetToGrpd : PGrpd ⥤ Grpd`
biject (via `lam` and `inversion`) with
lifts of `pre A σ ⋙ B : ∫ σ ⋙ A ⥤ Grpd` along `forgetToGrpd : PGrpd ⥤ Grpd`
biject (since the Grothendieck construction is a pullback) with
lifts of `pre A σ : ∫ σ ⋙ A ⥤ ∫ A` along `forget : ∫ B ⥤ ∫ A`.

The function `equivFun` is the forward direction in this bijection.
The function `equivInv` is the inverse direction in this bijection.
-/
def equivFun (F : Δ ⥤ ∫ pi A B) (hF : F ⋙ forget = σ) : ∫ σ ⋙ A ⥤ ∫ B :=
  (isPullback B).lift (inversion (pre A σ ⋙ B) (F ⋙ toPGrpd _) (by
    rw [Functor.assoc, toPGrpd_forgetToGrpd, ← Functor.assoc, hF, pi_comp]))
  (pre A σ) (inversion_comp_forgetToGrpd ..)

lemma equivFun_comp_forget (F : Δ ⥤ ∫ pi A B) (hF : F ⋙ forget = σ) :
    equivFun B F hF ⋙ forget = pre A σ := by
  simp [equivFun, Functor.IsPullback.fac_right]

@[inherit_doc equivFun]
def equivInv (G : ∫ σ ⋙ A ⥤ ∫ B) (hG : G ⋙ forget = pre A σ) : Δ ⥤ ∫ pi A B :=
  (isPullback (pi A B)).lift (lam (σ ⋙ A) (G ⋙ toPGrpd _)) σ (by
    rw [lam_comp_forgetToGrpd, ← pi_comp, Functor.assoc,
      toPGrpd_forgetToGrpd, ← Functor.assoc, hG])

lemma equivInv_comp_forget (G : ∫ σ ⋙ A ⥤ ∫ B) (hG : G ⋙ forget = pre A σ) :
    equivInv B G hG ⋙ forget = σ := by
  simp [equivInv, Functor.IsPullback.fac_right]

lemma equivInv_equivFun (F : Δ ⥤ ∫ pi A B) (hF : F ⋙ forget = σ) :
    equivInv B (equivFun B F hF) (equivFun_comp_forget B F hF) = F := by
  simp only [equivFun, equivInv]
  apply (isPullback _).hom_ext
  · rw [Functor.IsPullback.fac_left, Functor.IsPullback.fac_left, lam_inversion]
  · rw! [Functor.IsPullback.fac_right, hF]
    rfl

lemma equivFun_equivInv (G : ∫ σ ⋙ A ⥤ ∫ B) (hG : G ⋙ forget = pre A σ) :
    equivFun B (equivInv B G hG) (equivInv_comp_forget B G hG) = G := by
  simp only [equivFun, equivInv]
  apply (isPullback B).hom_ext
  · have : pre A σ ⋙ B = (G ⋙ toPGrpd B) ⋙ PGrpd.forgetToGrpd := by
      rw [Functor.assoc, toPGrpd_forgetToGrpd, ← Functor.assoc, hG]
    rw! [Functor.IsPullback.fac_left, Functor.IsPullback.fac_left, this, inversion_lam]
    rfl
  · rw [Functor.IsPullback.fac_right, hG]

lemma equivFun_comp {Δ' : Type u} [Groupoid.{v} Δ'] {σ' : Δ' ⥤ Γ} (τ : Δ' ⥤ Δ) (hτ : τ ⋙ σ = σ')
    (F : Δ ⥤ ∫ pi A B) (hF : F ⋙ forget = σ) :
    equivFun B (τ ⋙ F) (by rw [Functor.assoc, hF, hτ]) =
    map (eqToHom (by aesop_cat)) ⋙ pre _ τ ⋙ equivFun B F hF := by
  cases hτ
  simp only [equivFun, pre_comp, eqToHom_refl, map_id_eq, Cat.of_α, Functor.id_comp]
  symm
  apply (isPullback B).lift_uniq
  · simp only [Functor.assoc, Functor.IsPullback.fac_left]
    rw [inversion_comp]
  · simp [Functor.assoc, Functor.IsPullback.fac_right]

lemma equivInv_comp {Δ' : Type u} [Groupoid.{v} Δ'] {σ' : Δ' ⥤ Γ} (τ : Δ' ⥤ Δ) (hτ : τ ⋙ σ = σ')
    (G : ∫ σ ⋙ A ⥤ ∫ B) (hG : G ⋙ forget = pre A σ) :
    equivInv B (map (eqToHom (Functor.assoc ..)) ⋙ pre _ τ ⋙ G)
    (by simp [map_id_eq, Functor.assoc, hG]) =
    τ ⋙ equivInv B G hG := by
  cases hτ
  simp [map_id_eq, equivInv]
  symm
  apply (isPullback (pi A B)).lift_uniq
  · simp only [Functor.assoc, Functor.IsPullback.fac_left]
    rw [lam_comp]
  · simp [Functor.assoc, Functor.IsPullback.fac_right]

end Over

end pi

end FunctorOperation

section
variable {Γ : Ctx}

open FunctorOperation

namespace UPi

def Pi {Γ : Ctx} {A : Γ ⟶ U.{v}.Ty} (B : U.ext A ⟶ U.{v}.Ty) : Γ ⟶ U.{v}.Ty :=
  USig.SigAux pi B

/-- Naturality for the formation rule for Π-types.
Also known as Beck-Chevalley. -/
lemma Pi_comp {Γ Δ : Ctx} (σ : Δ ⟶ Γ) {A : Γ ⟶ U.{v}.Ty} {σA : Δ ⟶ U.Ty}
    (eq : σ ≫ A = σA) (B : U.ext A ⟶ U.{v}.Ty) :
    Pi (U.substWk σ A σA eq ≫ B) = σ ≫ Pi B :=
  USig.SigAux_comp pi (by intros; rw [← pi_comp]) σ eq B

def lam {Γ : Ctx} {A : Γ ⟶ U.{v}.Ty} (b : U.ext A ⟶ U.{v}.Tm) : Γ ⟶ U.{v}.Tm :=
  USig.SigAux pi.lam b

lemma lam_comp {Γ Δ : Ctx} (σ : Δ ⟶ Γ) {A : Γ ⟶ U.{v}.Ty} {σA : Δ ⟶ U.Ty}
    (eq : σ ≫ A = σA) (b : U.ext A ⟶ U.{v}.Tm) :
    lam (U.substWk σ A σA eq ≫ b) = σ ≫ lam b :=
  USig.SigAux_comp pi.lam (by intros; rw [pi.lam_comp]) σ eq b

set_option backward.isDefEq.respectTransparency false in
lemma lam_tp {Γ : Ctx} {A : Γ ⟶ U.{v}.Ty} (B : U.ext A ⟶ U.Ty) (b : U.ext A ⟶ U.{v}.Tm)
    (b_tp : b ≫ U.tp = B) : UPi.lam b ≫ U.tp = Pi B := by
  subst b_tp
  dsimp [lam, Pi, U.tp]
  rw [← toCoreAsSmallEquiv_symm_apply_comp_right]
  rfl

set_option backward.isDefEq.respectTransparency false in
def unLam {Γ : Ctx} {A : Γ ⟶ U.{v}.Ty} (B : U.ext A ⟶ U.Ty) (f : Γ ⟶ U.Tm)
    (f_tp : f ≫ U.tp = UPi.Pi B) : U.ext A ⟶ U.{v}.Tm :=
  toCoreAsSmallEquiv.symm <| pi.inversion (toCoreAsSmallEquiv B) (toCoreAsSmallEquiv f) (by
    simp [U.tp] at f_tp
    rw [← toCoreAsSmallEquiv_apply_comp_right, f_tp]
    simp [Pi])

set_option backward.isDefEq.respectTransparency false in
lemma unLam_tp {Γ : Ctx} {A : Γ ⟶ U.{v}.Ty} (B : U.ext A ⟶ U.Ty) (f : Γ ⟶ U.Tm)
    (f_tp : f ≫ U.tp = UPi.Pi B) : UPi.unLam B f f_tp ≫ U.tp = B := by
  dsimp [unLam, U.tp]
  rw [← toCoreAsSmallEquiv_symm_apply_comp_right, toCoreAsSmallEquiv.symm_apply_eq,
    pi.inversion_comp_forgetToGrpd]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma unLam_lam {Γ : Ctx} {A : Γ ⟶ U.{v}.Ty} (B : U.ext A ⟶ U.Ty) (b : U.ext A ⟶ U.Tm)
    (b_tp : b ≫ U.tp = B) : UPi.unLam B (UPi.lam b) (lam_tp _ _ b_tp) = b := by
  subst b_tp
  simp only [unLam, lam, toCoreAsSmallEquiv.symm_apply_eq, U.tp, Grpd.comp_eq_comp,
    Equiv.apply_symm_apply]
  rw! [toCoreAsSmallEquiv_apply_comp_right]
  rw [pi.inversion_lam (toCoreAsSmallEquiv A) (toCoreAsSmallEquiv b)]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma lam_unLam {Γ : Ctx} {A : Γ ⟶ U.{v}.Ty} (B : U.ext A ⟶ U.Ty) (f : Γ ⟶ U.Tm)
    (f_tp : f ≫ U.tp = UPi.Pi B) : UPi.lam (UPi.unLam B f f_tp) = f := by
  have hf : toCoreAsSmallEquiv f ⋙ PGrpd.forgetToGrpd =
      pi (toCoreAsSmallEquiv A) (toCoreAsSmallEquiv B) := by
    have h := congrArg (toCoreAsSmallEquiv (Γ := Γ)) f_tp
    change toCoreAsSmallEquiv (f ⋙ Ctx.coreAsSmallFunctor PGrpd.forgetToGrpd) = _ at h
    rw [toCoreAsSmallEquiv_apply_comp_right] at h
    exact h.trans (by simp [Pi])
  refine toCoreAsSmallEquiv.injective ?_
  dsimp only [lam, USig.SigAux, unLam]
  exact (congrArg (pi.lam (toCoreAsSmallEquiv A)) (toCoreAsSmallEquiv.apply_symm_apply _)).trans
    (pi.lam_inversion (toCoreAsSmallEquiv A) (toCoreAsSmallEquiv B) (toCoreAsSmallEquiv f) hf)

end UPi

def UMonomorphicPi : Model.UnstructuredUniverse.PolymorphicPi U.{v} U.{v} U.{v} where
  Pi := UPi.Pi
  Pi_comp := UPi.Pi_comp
  lam _ b _ := UPi.lam b
  lam_comp _ _ _ _ _ _ _ := UPi.lam_comp ..
  lam_tp := UPi.lam_tp
  unLam := UPi.unLam
  unLam_tp := UPi.unLam_tp
  unLam_lam := UPi.unLam_lam
  lam_unLam := UPi.lam_unLam

end

end GroupoidModel
