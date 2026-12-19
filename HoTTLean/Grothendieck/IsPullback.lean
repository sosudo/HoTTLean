import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import HoTTLean.Pointed.Basic
import HoTTLean.ForMathlib
import HoTTLean.ForMathlib.CategoryTheory.Functor.IsPullback

universe v u v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

namespace Functor.Grothendieck

open Functor.IsPullback

section


variable {Γ : Type u} [Category.{v} Γ] {A : Γ ⥤ Cat.{v₁,u₁}}

variable (A)

def toPCat : ∫ A ⥤ PCat.{v₁,u₁} :=
  functorTo (forget _ ⋙ A) (fun x => x.fiber) (fun f => f.fiber)
    (fun x => Grothendieck.Hom.id_fiber x) (fun f g => Grothendieck.Hom.comp_fiber f g)

@[simp] theorem toPCat_obj_base (x) :
    ((toPCat A).obj x).base = A.obj x.base := by
  rfl

@[simp] theorem toPCat_obj_fiber (x) :
    ((toPCat A).obj x).fiber = x.fiber := by
  rfl

@[simp] theorem toPCat_map_base {x y} (f : x ⟶ y) :
    ((toPCat A).map f).base = A.map f.base := by
  rfl

@[simp] theorem toPCat_map_fiber {x y} (f : x ⟶ y) :
    ((toPCat A).map f).fiber = f.fiber := by
  rfl

-- formerly duplicated as `toPCat_comp_forgetPoint` and `comm_sq`
theorem toPCat_forgetToCat : toPCat A ⋙ PCat.forgetToCat
  = Grothendieck.forget A ⋙ A :=
  rfl

namespace IsPullback

variable {C : Type*} [Category C]
  (fst : C ⥤ PCat.{v₁, u₁})
  (snd : C ⥤ Γ)
  (w : fst ⋙ PCat.forgetToCat = snd ⋙ A)

def pt (x : C) : ⇓(fst.obj x) := (fst.obj x).fiber

def point {x y : C} (f : x ⟶ y) :
    (fst.map f)⟱.toFunctor.obj (pt fst x) ⟶ pt fst y :=
  (fst.map f).fiber

private lemma point_id (x : C) :
    point fst (𝟙 x) = eqToHom (by simp [pt]; rfl) :=
  PCat.map_id_fiber

private lemma point_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    point fst (f ≫ g) =
      eqToHom (by simp [pt]; rfl) ≫
        (fst.map g)⟱.toFunctor.map (point fst f) ≫ point fst g :=
  PCat.map_comp_fiber f g

variable {A} {fst} {snd}

@[simp] def liftObjFiber (x : C) : A.obj (snd.obj x) :=
  ((eqToHom w).app x).toFunctor.obj (pt fst x)

variable {x y : C} (f : x ⟶ y)

@[simp] def liftMapFiber : ((snd ⋙ A).map f).toFunctor.obj (liftObjFiber w x) ⟶ liftObjFiber w y :=
  let m1 := ((eqToHom w).app y).toFunctor.map (point fst f)
  let m2 := (eqToHom ((eqToHom w).naturality f).symm).toNatTrans.app
    (pt fst x)
  m2 ≫ m1

theorem liftMapFiber_id (x : C) : liftMapFiber w (𝟙 x) = eqToHom (by simp) := by
  dsimp [liftMapFiber]
  rw [point_id, eqToHom_map]
  have hm2 : (eqToHom ((eqToHom w).naturality (𝟙 x)).symm).toNatTrans.app (pt fst x) =
      eqToHom (Functor.congr_obj
        (congrArg Cat.Hom.toFunctor ((eqToHom w).naturality (𝟙 x)).symm) (pt fst x)) :=
    (NatTrans.congr_app (Cat.Hom₂.eqToHom_toNatTrans _) _).trans (eqToHom_app _ _)
  rw [hm2, eqToHom_trans]

theorem liftMapFiber_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    liftMapFiber w (f ≫ g) =
    eqToHom (by simp)
    ≫ (A.map (snd.map g)).toFunctor.map (liftMapFiber w f)
    ≫ liftMapFiber w g := by
  have hgNatNatF :=
    (eqToHom ((eqToHom w).naturality g).symm).toNatTrans.naturality (point fst f)
  have h := congr_arg (λ x ↦ x ≫ ((eqToHom w).app z).toFunctor.map (point fst g)) hgNatNatF
  dsimp at h
  simp only [Category.assoc] at h
  dsimp [liftMapFiber]
  rw [point_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc _ _ (((eqToHom w).app z).toFunctor.map (point fst g)), h]
  simp only [Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, eqToHom_map, Category.assoc]
  apply eq_of_heq
  have cancel2 : ∀ {a b c d : A.obj (snd.obj z)}
      (h1 : a = b) (h2 : b = c) (f : c ⟶ d),
      eqToHom h1 ≫ eqToHom h2 ≫ f ≍ f := by
    intro a b c d h1 h2 f
    subst h1 h2
    simp
  have cancel3 : ∀ {a b c d e : A.obj (snd.obj z)}
      (h1 : a = b) (h2 : b = c) (h3 : c = d) (f : d ⟶ e),
      eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 ≫ f ≍ f := by
    intro a b c d e h1 h2 h3 f
    subst h1 h2 h3
    simp
  refine (cancel2 _ _ _).trans ?_
  symm
  apply cancel3

variable (fst) (snd)

def lift : C ⥤ Grothendieck A := functorTo snd
    (liftObjFiber w)
    (liftMapFiber w)
    (liftMapFiber_id w)
    (liftMapFiber_comp w)

@[simp] theorem lift_obj_base (x) :
    ((lift fst snd w).obj x).base = snd.obj x := by
  simp [lift]

@[simp] theorem lift_obj_fiber (x) :
    ((lift fst snd w).obj x).fiber = liftObjFiber w x := by
  rfl

@[simp] theorem lift_map_base {x y} (f : x ⟶ y) :
    ((lift fst snd w).map f).base = snd.map f := by
  rfl

@[simp] theorem lift_map_fiber {x y} (f : x ⟶ y) :
    ((lift fst snd w).map f).fiber = liftMapFiber w f := by
  rfl

@[simp] theorem fac_right : lift fst snd w ⋙ Grothendieck.forget A = snd := by
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

@[simp] theorem fac_left : lift fst snd w ⋙ Grothendieck.toPCat A = fst := by
  apply Grothendieck.FunctorTo.hext
  · exact w.symm
  · intro x
    have hL : ((lift fst snd w ⋙ Grothendieck.toPCat A).obj x).fiber =
        ((eqToHom w).app x).toFunctor.obj (pt fst x) := rfl
    have happ : (eqToHom w).app x = eqToHom (Functor.congr_obj w x) := eqToHom_app w x
    have hobj : ((eqToHom w).app x).toFunctor.obj (pt fst x) ≍ pt fst x := by
      rw [happ, Cat.eqToHom_obj]
      exact cast_heq _ _
    exact (heq_of_eq hL).trans hobj
  · intro x y f
    have hL : ((lift fst snd w ⋙ Grothendieck.toPCat A).map f).fiber =
        (eqToHom ((eqToHom w).naturality f).symm).toNatTrans.app (pt fst x) ≫
          ((eqToHom w).app y).toFunctor.map (point fst f) := rfl
    have hm2 : (eqToHom ((eqToHom w).naturality f).symm).toNatTrans.app (pt fst x) =
        eqToHom (Functor.congr_obj
          (congrArg Cat.Hom.toFunctor ((eqToHom w).naturality f).symm) (pt fst x)) :=
      (NatTrans.congr_app (Cat.Hom₂.eqToHom_toNatTrans _) _).trans (eqToHom_app _ _)
    have happ : (eqToHom w).app y = eqToHom (Functor.congr_obj w y) := eqToHom_app w y
    have hm1 : ((eqToHom w).app y).toFunctor.map (point fst f) ≍ point fst f := by
      rw [happ, Cat.map_eqToHom]
      simp [cast_heq]
    exact (heq_of_eq (hL.trans (congrArg (· ≫ _) hm2))).trans
      ((eqToHom_comp_heq _ _).trans hm1)

theorem lift_uniq (m : C ⥤ Grothendieck A)
    (hl : m ⋙ Grothendieck.toPCat A = fst)
    (hr : m ⋙ Grothendieck.forget A = snd) :
    m = lift _ _ w := by
  apply Grothendieck.FunctorTo.hext
  · rw [hr, fac_right]
  · intro x
    subst hl hr
    have hR : ((lift (m ⋙ Grothendieck.toPCat A) (m ⋙ Grothendieck.forget A) w).obj x).fiber =
        ((eqToHom w).app x).toFunctor.obj (pt (m ⋙ Grothendieck.toPCat A) x) := rfl
    have happ : (eqToHom w).app x = eqToHom (Functor.congr_obj w x) := eqToHom_app w x
    have hobj : ((eqToHom w).app x).toFunctor.obj (pt (m ⋙ Grothendieck.toPCat A) x) ≍
        pt (m ⋙ Grothendieck.toPCat A) x := by
      rw [happ, Cat.eqToHom_obj]
      exact cast_heq _ _
    exact ((heq_of_eq hR).trans hobj).symm
  · intro x y f
    subst hl hr
    have hR : ((lift (m ⋙ Grothendieck.toPCat A) (m ⋙ Grothendieck.forget A) w).map f).fiber =
        (eqToHom ((eqToHom w).naturality f).symm).toNatTrans.app
            (pt (m ⋙ Grothendieck.toPCat A) x) ≫
          ((eqToHom w).app y).toFunctor.map (point (m ⋙ Grothendieck.toPCat A) f) := rfl
    have hm2 : (eqToHom ((eqToHom w).naturality f).symm).toNatTrans.app
          (pt (m ⋙ Grothendieck.toPCat A) x) =
        eqToHom (Functor.congr_obj
          (congrArg Cat.Hom.toFunctor ((eqToHom w).naturality f).symm)
          (pt (m ⋙ Grothendieck.toPCat A) x)) :=
      (NatTrans.congr_app (Cat.Hom₂.eqToHom_toNatTrans _) _).trans (eqToHom_app _ _)
    have happ : (eqToHom w).app y = eqToHom (Functor.congr_obj w y) := eqToHom_app w y
    have hm1 : ((eqToHom w).app y).toFunctor.map (point (m ⋙ Grothendieck.toPCat A) f) ≍
        point (m ⋙ Grothendieck.toPCat A) f := by
      rw [happ, Cat.map_eqToHom]
      simp [cast_heq]
    exact ((heq_of_eq (hR.trans (congrArg (· ≫ _) hm2))).trans
      ((eqToHom_comp_heq _ _).trans hm1)).symm

theorem hom_ext {m n : C ⥤ Grothendieck A}
    (hl : m ⋙ Grothendieck.toPCat A = n ⋙ Grothendieck.toPCat A)
    (hr : m ⋙ Grothendieck.forget A = n ⋙ Grothendieck.forget A) :
    m = n := by
  have wm : (m ⋙ toPCat A) ⋙ PCat.forgetToCat = (m ⋙ forget A) ⋙ A := by
    rw [Functor.assoc, toPCat_forgetToCat, Functor.assoc]
  have wn : (n ⋙ toPCat A) ⋙ PCat.forgetToCat = (n ⋙ forget A) ⋙ A := by
    rw [Functor.assoc, toPCat_forgetToCat, Functor.assoc]
  rw [lift_uniq _ _ wm m rfl rfl, lift_uniq _ _ wn n rfl rfl]
  congr 1

def aux {C : Type*} [inst : Category C] (Cn : C ⥤ PCat) (Cw : C ⥤ Γ)
    (hC : Cn ⋙ forget (𝟭 Cat) = Cw ⋙ A) :
    (lift : C ⥤ Grothendieck A) ×'
    lift ⋙ toPCat A = Cn ∧
    lift ⋙ forget A = Cw ∧
    ∀ {l0 l1 : C ⥤ Grothendieck A}, l0 ⋙ toPCat A = l1 ⋙ toPCat A →
    l0 ⋙ forget A = l1 ⋙ forget A → l0 = l1 :=
  ⟨ lift Cn Cw hC, fac_left _ _ _, fac_right _ _ _, hom_ext ⟩

end IsPullback

open _root_.CategoryTheory.Functor.Grothendieck.IsPullback

/--
The following square is a (meta-theoretic) pullback of functors
  Grothendieck A --- toPCat ----> PCat
        |                           |
        |                           |
 Grothendieck.forget        PCat.forgetToCat
        |                           |
        v                           v
        Γ--------------A---------> Cat
-/
def isPullback : Functor.IsPullback (toPCat A) (forget _) (forget _) A :=
  ofUniversal (toPCat A) (forget _) (forget _) A (toPCat_forgetToCat _)
  (fun Cn Cw hC => aux Cn Cw hC)
  (fun Cn Cw hC => aux Cn Cw hC)

end

end Functor.Grothendieck

end CategoryTheory
