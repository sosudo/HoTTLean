import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import HoTTLean.ForMathlib
import HoTTLean.Grothendieck.Groupoidal.Basic
import HoTTLean.ForMathlib.CategoryTheory.Functor.IsPullback

/-!
Here we define pointed categories and pointed groupoids as well as prove some basic lemmas.
-/

universe w v u v₁ u₁ v₂ u₂

noncomputable section

namespace CategoryTheory

attribute [local simp] eqToHom_map Grpd.id_eq_id Grpd.comp_eq_comp Functor.id_comp

open _root_.CategoryTheory.Functor

-- intended to be used with explicit universe parameters
set_option linter.checkUnivs false in
abbrev PCat := ∫ 𝟭 Cat.{v,u}

namespace PCat

open Grothendieck

-- TODO remove this
/-- The functor that takes PCat to Cat by forgetting the points-/
abbrev forgetToCat : PCat.{v,u} ⥤ Cat.{v,u} :=
  Functor.Grothendieck.forget _

-- write using `\d=`
prefix:max "⇓" => forgetToCat.obj

-- write using `\d==`
postfix:max "⟱" => forgetToCat.map

@[local simp] lemma forgetToCat_map {C D : PCat} (F : C ⟶ D) :
    F⟱ = F.base := rfl

@[simp]
theorem id_obj {C : PCat} (X : C.base) : (𝟙 C)⟱.toFunctor.obj X = X :=
  rfl

@[simp]
theorem id_map {C : PCat} {X Y : C.base} (f : X ⟶ Y) :
    (𝟙 C)⟱.toFunctor.map f = f :=
  rfl

@[simp] lemma id_fiber {C : PCat} : Hom.fiber (𝟙 C) = 𝟙 _ := rfl

@[simp]
theorem comp_obj {C D E : PCat} (F : C ⟶ D) (G : D ⟶ E) (X : C.base) :
    (F ≫ G)⟱.toFunctor.obj X = G⟱.toFunctor.obj (F⟱.toFunctor.obj X) :=
  rfl

@[simp]
theorem comp_map {C D E : PCat} (F : C ⟶ D) (G : D ⟶ E) {X Y : C.base}
    (f : X ⟶ Y) : (F ≫ G)⟱.toFunctor.map f = G⟱.toFunctor.map (F⟱.toFunctor.map f) :=
  rfl

@[simp] lemma comp_fiber {C D E : PCat} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).fiber = G⟱.toFunctor.map F.fiber ≫ G.fiber := by
  rw [Grothendieck.Hom.comp_fiber]
  exact Category.id_comp _

-- formerly `map_id_point`
@[simp] theorem map_id_fiber {C : Type u} [Category.{v} C] {F : C ⥤ PCat}
    {x : C} : (F.map (𝟙 x)).fiber =
    eqToHom (by simp) := by
  have h : (F.map (𝟙 x)).fiber = eqToHom (by simp) ≫ 𝟙 (F.obj x).fiber :=
    Grothendieck.Hom.congr (F.map_id x)
  rw [Category.comp_id] at h
  exact h

-- formerly `map_comp_point`
@[simp] theorem map_comp_fiber {C : Type u} [Category.{v} C] {F : C ⥤ PCat}
    {x y z: C} (f : x ⟶ y) (g : y ⟶ z) : (F.map (f ≫ g)).fiber =
    eqToHom (by simp; rfl) ≫ (F.map g)⟱.toFunctor.map (F.map f).fiber ≫ (F.map g).fiber := by
  have h := Grothendieck.Hom.congr (F.map_comp f g)
  rw [comp_fiber] at h
  exact h

/-- This is the proof of equality used in the eqToHom in `PCat.eqToHom_point` -/
theorem eqToHom_point_aux {P1 P2 : PCat.{v,u}} (eq : P1 = P2) :
    (eqToHom eq)⟱.toFunctor.obj P1.fiber = P2.fiber := by
  subst eq
  simp
  rfl

/-- This shows that the fiber map of an eqToHom in PCat is an eqToHom-/
theorem eqToHom_fiber {P1 P2 : PCat.{v,u}} (eq : P1 = P2) :
    (eqToHom eq).fiber = (eqToHom (eqToHom_point_aux eq)) := by
  subst eq
  simp
  rfl

section
variable {Γ : Type u₂} [Category.{v₂} Γ]

-- TODO factor through `objFiber'`
section
variable (α : Γ ⥤ PCat.{v₁,u₁})

-- formerly `objPt`
def objFiber (x : Γ) : ⇓(α.obj x) := (α.obj x).fiber

-- formerly `mapObjPt`
def mapObjFiber {x y : Γ} (f : x ⟶ y) : ⇓(α.obj y) :=
    (α.map f)⟱.toFunctor.obj (objFiber α x)

-- formerly `mapPoint`
def mapFiber {x y : Γ} (f : x ⟶ y) :
    mapObjFiber α f ⟶ objFiber α y := (α.map f).fiber

-- formerly `mapPoint_id`
@[simp] theorem mapFiber_id {x} : mapFiber α (𝟙 x) =
    eqToHom (by simp [mapObjFiber]; rfl) :=
  map_id_fiber

-- formerly `mapPoint_comp`
theorem mapFiber_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    mapFiber α (f ≫ g) = eqToHom (by simp [mapObjFiber, objFiber]; rfl)
      ≫ (α.map g)⟱.toFunctor.map (mapFiber α f) ≫ mapFiber α g :=
  map_comp_fiber f g

theorem mapFiber_inv {x y} (f : x ⟶ y) [IsIso f] :
    mapFiber α (inv f) = eqToHom (Functor.map_inv α f ▸ rfl) ≫ (inv (α.map f)).fiber :=
  Grothendieck.Hom.congr (Functor.map_inv α f)

end

theorem eqToHom_base_map {x y : PCat} (eq : x = y) {a b} (f : a ⟶ b) :
    (eqToHom eq).base.toFunctor.map f =
      eqToHom (by simp) ≫ (eqToHom (by simp [eq] : x.base = y.base)).toFunctor.map f ≫
        eqToHom (by simp) := by
  cases eq
  exact (by simp : f = 𝟙 a ≫ f ≫ 𝟙 b)

end

def asSmallFunctor : PCat.{v, u} ⥤ PCat.{max w v u, max w v u} :=
  Grothendieck.functorTo
    (Functor.Grothendieck.forget _ ⋙ Cat.asSmallFunctor.{w,v,u})
    (fun x => ⟨x.fiber⟩)
    (fun f => ⟨f.fiber⟩)
    (fun _ => rfl)
    (fun _ _ => rfl)

end PCat

/- Implementation note:
  Unlike with `Grothendieck.Groupoidal` we simplify everything down to
  the underlying `Grothendieck` definitions
-/

-- intended to be used with explicit universe parameters
set_option linter.checkUnivs false in
abbrev PGrpd := Functor.Grothendieck Grpd.forgetToCat.{v,u}

namespace PGrpd

open Grothendieck Grpd

-- TODO remove this
/-- The functor that takes PGrpd to Grpd by forgetting the points -/
abbrev forgetToGrpd : PGrpd.{v,u} ⥤ Grpd.{v,u} :=
  Functor.Grothendieck.forget _

/-- The forgetful functor from PGrpd to PCat -/
def forgetToPCat : PGrpd.{v,u} ⥤ PCat.{v,u} :=
  pre (Functor.id Cat) forgetToCat

-- write using `\d=`
prefix:max "⇓" => forgetToGrpd.obj

-- write using `\d==`
postfix:max "⟱" => forgetToGrpd.map

@[local simp] lemma forgetToGrpd_map {C D : PGrpd} (F : C ⟶ D) :
    F⟱ = F.base := rfl

@[simp]
theorem id_obj {C : PGrpd} (X : C.base) : (𝟙 C)⟱.obj X = X :=
  rfl

@[simp]
theorem id_map {C : PGrpd} {X Y : C.base} (f : X ⟶ Y) :
    (𝟙 C)⟱.map f = f :=
  rfl

@[simp] lemma id_fiber {C : PGrpd} : Hom.fiber (𝟙 C) = 𝟙 _ := rfl

@[simp]
theorem comp_obj {C D E : PGrpd} (F : C ⟶ D) (G : D ⟶ E) (X : C.base) :
    (F ≫ G)⟱.obj X = G⟱.obj (F⟱.obj X) :=
  rfl

@[simp]
theorem comp_map {C D E : PGrpd} (F : C ⟶ D) (G : D ⟶ E) {X Y : C.base}
    (f : X ⟶ Y) : (F ≫ G)⟱.map f = G⟱.map (F⟱.map f) :=
  rfl

-- formerly `comp_point`
@[simp] lemma comp_fiber {C D E : PGrpd} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).fiber = G⟱.map F.fiber ≫ G.fiber := by
  rw [Grothendieck.Hom.comp_fiber]
  exact Category.id_comp _

-- formerly `map_id_point`
@[simp] theorem map_id_fiber {C : Type u} [Category.{v} C] {F : C ⥤ PGrpd}
    {x : C} : (F.map (𝟙 x)).fiber =
    eqToHom (by simp [forgetToCat]) := by
  have h : (F.map (𝟙 x)).fiber = eqToHom (by simp [forgetToCat]) ≫ 𝟙 (F.obj x).fiber :=
    Grothendieck.Hom.congr (F.map_id x)
  rw [Category.comp_id] at h
  exact h

-- formerly `map_comp_point`
@[simp] theorem map_comp_fiber {C : Type u} [Category.{v} C] {F : C ⥤ PGrpd}
    {x y z: C} (f : x ⟶ y) (g : y ⟶ z) : (F.map (f ≫ g)).fiber =
    eqToHom (by simp [forgetToCat]; rfl) ≫
      (F.map g)⟱.map (F.map f).fiber ≫ (F.map g).fiber := by
  have h := Grothendieck.Hom.congr (F.map_comp f g)
  rw [comp_fiber] at h
  exact h

/-- This is the proof of equality used in the eqToHom in `PGrpd.eqToHom_point` -/
theorem eqToHom_point_aux {P1 P2 : PGrpd.{v,u}} (eq : P1 = P2) :
    (eqToHom eq)⟱.obj P1.fiber = P2.fiber := by
  subst eq
  simp
  rfl

/-- This shows that the fiber map of an eqToHom in PGrpd is an eqToHom-/
theorem eqToHom_fiber {P1 P2 : PGrpd.{v,u}} (eq : P1 = P2) :
    (eqToHom eq).fiber = (eqToHom (eqToHom_point_aux eq)) := by
  subst eq
  simp [forgetToCat]
  rfl

instance : forgetToGrpd.ReflectsIsomorphisms := by
  constructor
  intro A B F hiso
  rcases hiso with ⟨ G , hFG , hGF ⟩
  let G' : B.base ⟶ A.base := G
  have hFG' : F.base ≫ G' = 𝟙 A.base := hFG
  have hGF' : G' ≫ F.base = 𝟙 B.base := hGF
  let H : B ⟶ A := Hom.mk G' (G'.map (Groupoid.inv F.fiber)
    ≫ eqToHom (Functor.congr_obj hFG' A.fiber))
  refine ⟨H, ?_, ?_⟩
  · apply Grothendieck.Hom.hext
    · exact hFG'
    · have hcomp : G'.map F.fiber ≫ G'.map (Groupoid.inv F.fiber) = 𝟙 _ :=
        (G'.map_comp F.fiber (Groupoid.inv F.fiber)).symm.trans
          ((congrArg G'.map (Groupoid.comp_inv F.fiber)).trans (G'.map_id _))
      have h1 : (F ≫ H).fiber = eqToHom (Functor.congr_obj hFG' A.fiber) :=
        ((comp_fiber F H).trans (Category.assoc _ _ _).symm).trans
          ((congrArg (· ≫ eqToHom (Functor.congr_obj hFG' A.fiber)) hcomp).trans
            (Category.id_comp _))
      have h2 := id_fiber (C := A)
      exact ((heq_of_eq h1).trans (eqToHom_heq_id_cod _ _ _)).trans (heq_of_eq h2).symm
  · apply Grothendieck.Hom.hext
    · exact hGF'
    · have hmap : F.base.map H.fiber =
          F.base.map (G'.map (Groupoid.inv F.fiber)) ≫
            F.base.map (eqToHom (Functor.congr_obj hFG' A.fiber)) :=
        F.base.map_comp _ _
      have h0 : F.base.map (G'.map (Groupoid.inv F.fiber)) =
          eqToHom (Functor.congr_obj hGF' B.fiber) ≫ Groupoid.inv F.fiber ≫
            eqToHom (Functor.congr_obj hGF' (F.base.obj A.fiber)).symm :=
        Functor.congr_hom hGF' (Groupoid.inv F.fiber)
      have heq : F.base.map (eqToHom (Functor.congr_obj hFG' A.fiber)) =
          eqToHom (congrArg F.base.obj (Functor.congr_obj hFG' A.fiber)) :=
        eqToHom_map F.base _
      have hmid : eqToHom (Functor.congr_obj hGF' (F.base.obj A.fiber)).symm ≫
          eqToHom (congrArg F.base.obj (Functor.congr_obj hFG' A.fiber)) = 𝟙 _ := by
        simp
      have s1 : F.base.map H.fiber ≫ F.fiber =
          (F.base.map (G'.map (Groupoid.inv F.fiber)) ≫
            F.base.map (eqToHom (Functor.congr_obj hFG' A.fiber))) ≫ F.fiber :=
        congrArg (· ≫ F.fiber) hmap
      have s2 : (F.base.map (G'.map (Groupoid.inv F.fiber)) ≫
            F.base.map (eqToHom (Functor.congr_obj hFG' A.fiber))) ≫ F.fiber =
          eqToHom (Functor.congr_obj hGF' B.fiber) ≫ Groupoid.inv F.fiber ≫
            (eqToHom (Functor.congr_obj hGF' (F.base.obj A.fiber)).symm ≫
              eqToHom (congrArg F.base.obj (Functor.congr_obj hFG' A.fiber))) ≫ F.fiber :=
        (congrArg (fun z => z ≫ F.fiber) (congrArg₂ (· ≫ ·) h0 heq)).trans
          ((Category.assoc _ _ _).trans
            ((Category.assoc _ _ _).trans
              (congrArg (fun z => eqToHom (Functor.congr_obj hGF' B.fiber) ≫ z)
                ((Category.assoc _ _ _).trans
                  (congrArg (fun z => Groupoid.inv F.fiber ≫ z) (Category.assoc _ _ _).symm)))))
      have s3 : eqToHom (Functor.congr_obj hGF' B.fiber) ≫ Groupoid.inv F.fiber ≫
            (eqToHom (Functor.congr_obj hGF' (F.base.obj A.fiber)).symm ≫
              eqToHom (congrArg F.base.obj (Functor.congr_obj hFG' A.fiber))) ≫ F.fiber =
          eqToHom (Functor.congr_obj hGF' B.fiber) :=
        (congrArg (fun z => eqToHom (Functor.congr_obj hGF' B.fiber) ≫ Groupoid.inv F.fiber ≫ z)
          ((congrArg (fun z => z ≫ F.fiber) hmid).trans (Category.id_comp _))).trans
          ((congrArg (fun z => eqToHom (Functor.congr_obj hGF' B.fiber) ≫ z)
            (Groupoid.inv_comp F.fiber)).trans (Category.comp_id _))
      have h1 : (H ≫ F).fiber = eqToHom (Functor.congr_obj hGF' B.fiber) :=
        (comp_fiber H F).trans (s1.trans (s2.trans s3))
      have h2 := id_fiber (C := B)
      exact ((heq_of_eq h1).trans (eqToHom_heq_id_cod _ _ _)).trans (heq_of_eq h2).symm

section
variable {Γ : Type u₂} [Category.{v₂} Γ]

-- TODO factor through `objFiber'`
section
variable (α : Γ ⥤ PGrpd.{v₁,u₁})

-- formerly `objPt`
def objFiber (x : Γ) : ⇓(α.obj x) := (α.obj x).fiber

theorem objFiber_naturality {Δ : Type*} [Category Δ] (σ : Δ ⥤ Γ) (α : Γ ⥤ PGrpd) (x : Δ) :
    objFiber (σ ⋙ α) x = objFiber α (σ.obj x) :=
  rfl

-- formerly `mapObjPt`
def mapObjFiber {x y : Γ} (f : x ⟶ y) : ⇓(α.obj y) :=
    (α.map f)⟱.obj (objFiber α x)

-- formerly `mapPoint`
def mapFiber {x y : Γ} (f : x ⟶ y) :
    mapObjFiber α f ⟶ objFiber α y := (α.map f).fiber

-- formerly `mapPoint_id`
@[simp] theorem mapFiber_id {x} : mapFiber α (𝟙 x) =
    eqToHom (by simp [mapObjFiber]; rfl) :=
  map_id_fiber

-- formerly `mapPoint_comp`
theorem mapFiber_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    mapFiber α (f ≫ g)
    = eqToHom (by simp [mapObjFiber, objFiber]; rfl)
      ≫ (α.map g)⟱.map (mapFiber α f) ≫ mapFiber α g :=
  map_comp_fiber f g

theorem mapFiber_naturality {Δ : Type*} [Category Δ] (σ : Δ ⥤ Γ) {x y} (f : x ⟶ y) :
    mapFiber (σ ⋙ α) f = mapFiber α (σ.map f) := by
  dsimp [mapFiber]

end

section
/-
     ---------------> PGrpd
   α |                  |
     |                  | forgetToGrpd
     |                  V
    Γ ---------------> Grpd
            A
-/
variable {A : Γ ⥤ Grpd.{v₁,u₁}} {α : Γ ⥤ PGrpd.{v₁,u₁}} (h : α ⋙ PGrpd.forgetToGrpd = A)

/-- This definition ensures that we deal with the functor
(α ⋙ forgetToGrpd).obj x ⥤ A.obj x
as opposed to the
-/
@[simp] abbrev objFiber'EqToHom (x : Γ) : (α ⋙ forgetToGrpd).obj x ⥤ A.obj x :=
  eqToHom (Functor.congr_obj h x)

-- formerly `objPt'`
def objFiber' (x : Γ) : A.obj x :=
  (objFiber'EqToHom h x).obj (objFiber α x)

@[simp] lemma objFiber'_rfl (x : Γ) : objFiber' rfl x = objFiber α x := rfl

@[simp] theorem objFiber'_heq {x} : HEq (PGrpd.objFiber' h x) (α.obj x).fiber := by
  rw [PGrpd.objFiber', objFiber'EqToHom, Grpd.eqToHom_obj]
  exact cast_heq _ _

theorem objFiber'_naturality {Δ : Type*} [Category Δ] (σ : Δ ⥤ Γ) {A : Γ ⥤ Grpd.{v₁,u₁}}
    {α : Γ ⥤ PGrpd.{v₁,u₁}} (h : α ⋙ PGrpd.forgetToGrpd = A) (x : Δ) :
    @objFiber' _ _ (σ ⋙ A) (σ ⋙ α) (by rw [← h]; rfl) x = objFiber' h (σ.obj x) :=
  rfl

def mapFiber'EqToHom {x y : Γ} (f : x ⟶ y) : (A.map f).obj (objFiber' h x) ⟶
    (objFiber'EqToHom h y).obj (((α.map f).base).obj (α.obj x).fiber) :=
  eqToHom (by
  simp [Functor.congr_hom h.symm f, Functor.comp_obj, Grpd.comp_eq_comp, objFiber',
    Grpd.eqToHom_obj, cast_cast]
  rfl)

-- formerly `mapPoint'`
def mapFiber' {x y : Γ} (f : x ⟶ y) :
    (A.map f).obj (objFiber' h x) ⟶ objFiber' h y :=
  mapFiber'EqToHom h f ≫ (objFiber'EqToHom h y).map (α.map f).fiber

@[simp] theorem mapFiber'_rfl {x y : Γ} (f : x ⟶ y) : mapFiber' rfl f = mapFiber α f := by
  change eqToHom rfl ≫ (𝟭 _).map (α.map f).fiber = (α.map f).fiber
  simp

@[simp] theorem mapFiber'_id {x} :
    mapFiber' h (𝟙 x) = eqToHom (by simp) := by
  subst h
  rw [mapFiber'_rfl, mapFiber_id]
  rfl

@[simp] theorem mapFiber'_heq {x y} (f : x ⟶ y) :
    HEq (PGrpd.mapFiber' h f) (α.map f).fiber := by
  subst h
  rw [mapFiber'_rfl]
  rfl

theorem mapFiber'_naturality {Δ : Type*} [Category Δ] (σ : Δ ⥤ Γ) {x y} (f : x ⟶ y) :
    @mapFiber' _ _ (σ ⋙ A) (σ ⋙ α) (by rw [Functor.assoc, h]) _ _ f
    = mapFiber' h (σ.map f) := by
  subst h
  rw [mapFiber'_rfl, mapFiber'_rfl]
  rfl

theorem mapFiber'_comp'
    {A : Γ ⥤ Grpd.{v₁,u₁}} {α : Γ ⥤ PGrpd.{v₁,u₁}} (h : α ⋙ PGrpd.forgetToGrpd = A)
    {x y z} (f : x ⟶ y)
    (g : y ⟶ z) : mapFiber' h (f ≫ g)
    = eqToHom (by simp) ≫ (A.map g).map (mapFiber' h f) ≫ mapFiber' h g := by
  subst h
  rw [mapFiber'_rfl, mapFiber'_rfl, mapFiber'_rfl, mapFiber_comp]
  rfl

theorem mapFiber_inv {x y} (f : x ⟶ y) [IsIso f] :
    mapFiber α (inv f) = eqToHom (Functor.map_inv α f ▸ rfl) ≫ (inv (α.map f)).fiber :=
  Grothendieck.Hom.congr (Functor.map_inv α f)

theorem inv_mapFiber_heq {x y} (f : x ⟶ y) [IsIso f] :
    inv (mapFiber α f) ≍ ((α ⋙ forgetToGrpd).map f).map (mapFiber α (inv f)) := by
  change CategoryTheory.inv (α.map f).fiber ≍
    (Grpd.forgetToCat.map (α.map f).base).toFunctor.map (α.map (inv f)).fiber
  have hinv : (α.map (inv f)).fiber =
      eqToHom (Functor.map_inv α f ▸ rfl) ≫ (CategoryTheory.inv (α.map f)).fiber :=
    Grothendieck.Hom.congr (Functor.map_inv α f)
  rw [Functor.Grothendieck.inv_fiber, Functor.Grothendieck.invFiber, hinv,
    Functor.map_comp, eqToHom_map]
  exact (eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _).symm

end

theorem Functor.hext (F G : Γ ⥤ PGrpd)
    (hbase : F ⋙ forgetToGrpd = G ⋙ forgetToGrpd)
    (hfiber_obj : ∀ x : Γ, HEq (F.obj x).fiber (G.obj x).fiber)
    (hfiber_map : ∀ {x y : Γ} (f : x ⟶ y), HEq (F.map f).fiber (G.map f).fiber)
    : F = G :=
  Grothendieck.FunctorTo.hext F G hbase hfiber_obj hfiber_map

section
variable {Γ : Type u₁} [Category.{v₁} Γ]
variable (A : Γ ⥤ Grpd) (fibObj : Π (x : Γ), A.obj x)
    (fibMap : Π {x y : Γ} (f : x ⟶ y),
      (A.map f).obj (fibObj x) ⟶ fibObj y)

theorem functorTo_map_id_aux (x : Γ) : (A.map (𝟙 x)).obj (fibObj x) = fibObj x := by
  simp

theorem functorTo_map_comp_aux {x y z : Γ} (f : x ⟶ y) (g : y ⟶ z) :
    (A.map (f ≫ g)).obj (fibObj x)
    = (A.map g).obj ((A.map f).obj (fibObj x)) := by
  simp

section
variable
    (map_id : Π (x : Γ), fibMap (CategoryStruct.id x) = eqToHom (functorTo_map_id_aux _ _ _))
    (map_comp : Π {x y z : Γ} (f : x ⟶ y) (g : y ⟶ z), fibMap (f ≫ g)
      = eqToHom (functorTo_map_comp_aux _ _ _ _) ≫ (A.map g).map (fibMap f) ≫ fibMap g)

/-- To define a functor into `PGrpd` we can make use of an existing functor into `Grpd`.
  This is definitinoally just `Grothendieck.functorTo`,
  but giving the user a slightly less bloated context. -/
def functorTo : Γ ⥤ PGrpd := Grothendieck.functorTo A fibObj fibMap map_id map_comp

@[simp] theorem functorTo_obj_base (x) :
    ((functorTo A fibObj fibMap map_id map_comp).obj x).base = A.obj x :=
  rfl

@[simp] theorem functorTo_obj_fiber (x) :
    ((functorTo A fibObj fibMap map_id map_comp).obj x).fiber = fibObj x :=
  rfl

@[simp] theorem functorTo_map_base {x y} (f : x ⟶ y) :
    ((functorTo A fibObj fibMap map_id map_comp).map f).base = A.map f :=
  rfl

@[simp] theorem functorTo_map_fiber {x y} (f : x ⟶ y) :
    ((functorTo A fibObj fibMap map_id map_comp).map f).fiber = fibMap f :=
  rfl

variable {A} {fibObj} {fibMap} {map_id} {map_comp}
@[simp] theorem functorTo_forget :
    functorTo _ _ _ map_id map_comp ⋙ Functor.Grothendieck.forget _ = A :=
  rfl

end

end

theorem congr {X Y : PGrpd} {f g : X ⟶ Y} (h : f = g) :
    f.fiber = eqToHom (by subst h; rfl) ≫ g.fiber := by
  subst h
  dsimp
  simp

end
end PGrpd

end CategoryTheory

end
