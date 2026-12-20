import HoTTLean.Groupoids.ClovenIsofibration
import HoTTLean.Groupoids.Pi
import HoTTLean.ForMathlib.CategoryTheory.MorphismProperty.Limits
import HoTTLean.ForMathlib.CategoryTheory.MorphismProperty.OverAdjunction
import HoTTLean.ForMathlib.CategoryTheory.Clan

/-! ## Split isofibrations of groupoids as a π-clan -/

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

noncomputable section

namespace CategoryTheory

open Functor.Groupoidal

namespace Grpd

/-- A functor between groupoids is a split isofibration if it admits a split cloven
isofibration structure. -/
def SplitIsofibration : MorphismProperty Grpd.{v, u} :=
  fun _ _ F => ∃ I : F.ClovenIsofibration, I.IsSplit

namespace SplitIsofibration

variable {B A : Grpd} {F : B ⟶ A} (hF : SplitIsofibration F)

/-- Choose a cloven isofibration structure for a split isofibration. -/
def splitIsofibration : F.ClovenIsofibration := hF.choose

instance : (splitIsofibration hF).IsSplit := hF.choose_spec

/-- The Grothendieck construction on the classifier is isomorphic to `B`,
now as objects in `Grpd`. -/
def grothendieckClassifierIso : Grpd.of (∫ hF.splitIsofibration.classifier) ≅ B :=
  Grpd.mkIso (Functor.ClovenIsofibration.grothendieckClassifierIso hF.splitIsofibration)

lemma grothendieckClassifierIso_inv_comp_forget :
    hF.grothendieckClassifierIso.inv ⋙ homOf Functor.Groupoidal.forget = F :=
  Functor.ClovenIsofibration.grothendieckClassifierIso.inv_comp_forget hF.splitIsofibration

end SplitIsofibration

instance instIsStableUnderBaseChangeSplitIsofibration :
    SplitIsofibration.{u, u}.IsStableUnderBaseChange where
  of_isPullback pb hG :=
    ⟨Functor.ClovenIsofibration.ofIsPullback _ _ _ _
      (Grpd.functorIsPullback pb) hG.splitIsofibration, inferInstance⟩

instance instIsMultiplicativeSplitIsofibration : SplitIsofibration.IsMultiplicative where
  id_mem _ := ⟨Functor.ClovenIsofibration.id _, inferInstance⟩
  comp_mem _ _ hF hG :=
    ⟨Functor.ClovenIsofibration.comp hF.splitIsofibration hG.splitIsofibration, inferInstance⟩

instance instRespectsIsoSplitIsofibration : SplitIsofibration.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition (fun _ _ F hF =>
    ⟨Functor.ClovenIsofibration.iso {
      hom := F
      inv := have : IsIso F := hF; CategoryTheory.inv F
      hom_inv_id := by rw [← Grpd.comp_eq_comp]; simp
      inv_hom_id := by rw [← Grpd.comp_eq_comp]; simp },
      inferInstance⟩)

lemma IsTerminal.SplitIsofibration {X Y : Grpd.{v, v}} (F : X ⟶ Y) (t : Limits.IsTerminal Y) :
    SplitIsofibration F := by
  let i := t.uniqueUpToIso chosenTerminalIsTerminal
  convert_to Grpd.SplitIsofibration ((F ≫ i.hom) ≫ i.inv)
  · simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply MorphismProperty.RespectsIso.postcomp
  exact ⟨_, Functor.ClovenIsofibration.toDiscretePUnit.IsSplit ..⟩

instance instHasObjectsSplitIsofibration : SplitIsofibration.{v, v}.HasObjects where
  obj_mem := Grpd.IsTerminal.SplitIsofibration

section

open Functor.ClovenIsofibration

/-- The object part (a groupoid) of the pushforward along `F`, of `G`,
defined as the Grothendieck construction applied to (unstructured) Pi-type construction
in the HoTTLean groupoid model. -/
def pushforwardLeft {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F) {G : C ⟶ B}
    (hG : SplitIsofibration G) : Grpd :=
  Grpd.of <| Functor.ClovenIsofibration.pushforward hF.splitIsofibration hG.splitIsofibration

/-- The morphism part (a functor) of the pushforward along `F`, of `G`.
This is defined as the forgetful functor from the Grothendieck construction. -/
def pushforwardHom {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F) {G : C ⟶ B}
    (hG : SplitIsofibration G) : pushforwardLeft hF hG ⟶ A :=
  Grpd.homOf Functor.Groupoidal.forget

/-- The pushforward along `F`, of `G`, as an object in the over category. -/
abbrev pushforward {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F) {G : C ⟶ B}
    (hG : SplitIsofibration G) : Over A :=
  Over.mk (pushforwardHom hF hG)

lemma pushforward.hom {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F) {G : C ⟶ B}
    (hG : SplitIsofibration G) : (pushforward hF hG).hom = pushforwardHom .. :=
  rfl

open Limits in
lemma pullback_isPullback {B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F)
    (σ : Over A) :
    IsPullback (pullback.snd σ.hom F ≫ hF.grothendieckClassifierIso.inv) (pullback.fst σ.hom F)
      (homOf Functor.Groupoidal.forget) σ.hom :=
  IsPullback.of_iso (IsPullback.of_hasPullback σ.hom F).flip (Iso.refl _)
    hF.grothendieckClassifierIso.symm (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.id_comp]; rfl)
    (Category.comp_id _)
    (Category.comp_id _)
    (Category.comp_id _)

lemma pre_classifier_isPullback {B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F)
    (σ : Over A) :
    IsPullback (homOf (pre hF.splitIsofibration.classifier σ.hom))
      (homOf Functor.Groupoidal.forget)
      (homOf Functor.Groupoidal.forget) σ.hom := by
  have outer_pb := Functor.Groupoidal.isPullback (σ.hom ⋙ hF.splitIsofibration.classifier)
  have right_pb := Functor.Groupoidal.isPullback (hF.splitIsofibration.classifier)
  have left_pb := Functor.IsPullback.Paste.ofRight' outer_pb.comm_sq outer_pb right_pb.comm_sq
    right_pb (pre _ _) (by
      apply right_pb.hom_ext
      · simp [Functor.IsPullback.fac_left]
      · simp [Functor.IsPullback.fac_right, pre_comp_forget])
  exact Grpd.isPullback left_pb

/--
```
∫(σ ⋙ classifier) --> ∫ classifier ≅ B
      |                   |
      |                   | forget ≅ F
      |                   |
      V                   V
      Δ   ------------->  A
                  σ
```
The two versions of the pullback are isomorphic.
-/
def grothendieckIsoPullback {B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F)
    (σ : Over A) :
    Grpd.of (∫ σ.hom ⋙ hF.splitIsofibration.classifier) ≅ Limits.pullback σ.hom F :=
  (pre_classifier_isPullback hF σ).isoIsPullback _ _ (pullback_isPullback hF σ)

lemma grothendieckIsoPullback_inv_comp_forget {B A : Grpd.{u, u}} {F : B ⟶ A}
    (hF : SplitIsofibration F) (σ : Over A) :
    (grothendieckIsoPullback hF σ).inv ⋙ Functor.Groupoidal.forget =
    Limits.pullback.fst σ.hom F := by
  exact (pre_classifier_isPullback hF σ).isoIsPullback_inv_snd _ _
    (pullback_isPullback hF σ)

lemma grothendieckIsoPullback_comp_hom_comp_fst {B A : Grpd.{u, u}} {F : B ⟶ A}
    (hF : SplitIsofibration F) (σ : Over A) :
    (grothendieckIsoPullback hF σ).hom ⋙ Limits.pullback.fst σ.hom F =
    Functor.Groupoidal.forget := by
  have := (pre_classifier_isPullback hF σ).isoIsPullback_hom_snd _ _
    (pullback_isPullback hF σ)
  rw [← Grpd.comp_eq_comp]
  exact this

lemma grothendieckIsoPullback_comp_hom_comp_snd {B A : Grpd.{u, u}} {F : B ⟶ A}
    (hF : SplitIsofibration F) (σ : Over A) :
    (grothendieckIsoPullback hF σ).hom ⋙ Limits.pullback.snd σ.hom F =
    pre hF.splitIsofibration.classifier σ.hom ⋙ hF.grothendieckClassifierIso.hom := by
  have := (pre_classifier_isPullback hF σ).isoIsPullback_hom_fst _ _
    (pullback_isPullback hF σ)
  rw [← Category.assoc, Iso.comp_inv_eq] at this
  exact this

open GroupoidModel.FunctorOperation.pi _root_.CategoryTheory.Functor in
set_option backward.isDefEq.respectTransparency false in
/-- The universal property of the pushforward, expressed as a (natural) bijection of hom sets. -/
def pushforwardHomEquiv {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F) {G : C ⟶ B}
    (hG : SplitIsofibration G) (σ : Over A) :
    (σ ⟶ pushforward hF hG) ≃ ((Over.pullback F).obj σ ⟶ Over.mk G) :=
  calc (σ ⟶ pushforward hF hG)
  _ ≃ {M : σ.left ⥤ hF.splitIsofibration.pushforward hG.splitIsofibration //
      M ⋙ Functor.Groupoidal.forget = σ.hom} :=
    { toFun M := ⟨M.left, M.w⟩
      invFun M := Over.homMk M.1 M.2 }
  _ ≃ {N : ∫ σ.hom ⋙ hF.splitIsofibration.classifier ⥤ C //
      N ⋙ G = pre hF.splitIsofibration.classifier σ.hom ⋙
      hF.splitIsofibration.grothendieckClassifierIso.hom} :=
    pushforward.homEquiv ..
  _ ≃ ((Over.pullback F).obj σ ⟶ Over.mk G) :=
    { toFun N := Over.homMk ((grothendieckIsoPullback hF σ).inv ≫ N.1) (by
        simp only [Over.pullback_obj_left, Over.mk_left, Over.mk_hom, Over.pullback_obj_hom]
        change (grothendieckIsoPullback hF σ).inv ⋙ N.1 ⋙ G = Limits.pullback.snd σ.hom F
        rw [N.2]
        exact (Iso.inv_comp_eq (α := grothendieckIsoPullback hF σ)).2
          (grothendieckIsoPullback_comp_hom_comp_snd hF σ).symm)
      invFun N := ⟨(grothendieckIsoPullback hF σ).hom ⋙ N.left, by
        have e : N.left ⋙ G = Limits.pullback.snd σ.hom F := N.w
        change ((grothendieckIsoPullback hF σ).hom ⋙ N.left) ⋙ G = _
        rw [Functor.assoc, e, grothendieckIsoPullback_comp_hom_comp_snd]
        rfl⟩
      left_inv a := by
        ext
        have h : (grothendieckIsoPullback hF σ).hom ⋙
            (grothendieckIsoPullback hF σ).inv = 𝟭 _ :=
          (grothendieckIsoPullback hF σ).hom_inv_id
        change (grothendieckIsoPullback hF σ).hom ⋙
          (grothendieckIsoPullback hF σ).inv ⋙ a.1 = a.1
        rw [← Functor.assoc, h, Functor.id_comp]
      right_inv a := by
        ext
        have h : (grothendieckIsoPullback hF σ).inv ⋙
            (grothendieckIsoPullback hF σ).hom = 𝟭 _ :=
          (grothendieckIsoPullback hF σ).inv_hom_id
        change (grothendieckIsoPullback hF σ).inv ⋙
          (grothendieckIsoPullback hF σ).hom ⋙ a.left = a.left
        rw [← Functor.assoc, h, Functor.id_comp] }

set_option backward.isDefEq.respectTransparency false in
lemma pushforwardHomEquiv_left {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F)
    {G : C ⟶ B} (hG : SplitIsofibration G) {X : Over A} (g : X ⟶ pushforward hF hG) :
    ((pushforwardHomEquiv hF hG X) g).left =
    (grothendieckIsoPullback hF X).inv ⋙
      GroupoidModel.FunctorOperation.pi.Over.equivFun
        (pushforward.strictifyClovenIsofibration
          hF.splitIsofibration hG.splitIsofibration).classifier g.left g.w ⋙
      (pushforward.strictifyClovenIsofibration hF.splitIsofibration
        hG.splitIsofibration).grothendieckClassifierIso.hom := by
  simp only [pushforwardHomEquiv, Trans.trans, Equiv.trans_apply, Equiv.coe_fn_mk,
    Over.homMk_left]
  change (grothendieckIsoPullback hF X).inv ⋙
    ((pushforward.homEquiv hF.splitIsofibration hG.splitIsofibration X.hom) ⟨g.left, g.w⟩).1 = _
  rw [pushforward.homEquiv_apply_coe]

private lemma map_eqToHom_comp_pre {D C E : Type*} [Category D] [Category C] [Category E]
    (F : C ⥤ Grpd) (G : D ⥤ C) (H : E ⥤ D) (K : E ⥤ C) (e : H ⋙ G = K) :
    map (eqToHom (by rw [← e, Functor.assoc])) ⋙ pre (G ⋙ F) H ⋙ pre F G =
    pre F K := by
  subst e
  simp [← pre_comp, map_id_eq]

set_option backward.isDefEq.respectTransparency false in
lemma pushforwardHomEquiv_comp {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F)
    {G : C ⟶ B} (hG : SplitIsofibration G) {X X' : Over A} (f : X ⟶ X')
    (g : X' ⟶ pushforward hF hG) :
    (pushforwardHomEquiv hF hG X) (f ≫ g) =
    (Over.pullback F).map f ≫ (pushforwardHomEquiv hF hG X') g := by
  ext
  simp only [Over.pullback_obj_left, Over.mk_left, pushforwardHomEquiv_left, Over.comp_left,
    Grpd.comp_eq_comp]
  have e1 : f.left ⋙ X'.hom = X.hom := by rw [← Grpd.comp_eq_comp]; exact f.w
  have e2 : g.left ⋙ Functor.Groupoidal.forget = X'.hom := g.w
  have heq_fun := GroupoidModel.FunctorOperation.pi.Over.equivFun_comp
    (pushforward.strictifyClovenIsofibration hF.splitIsofibration hG.splitIsofibration).classifier
    (σ := X'.hom) (σ' := X.hom) f.left e1 g.left e2
  have hsq :
      ((grothendieckIsoPullback hF X).inv ⋙
          map (eqToHom (by rw [← Functor.assoc, e1]))) ⋙
        pre (X'.hom ⋙ hF.splitIsofibration.classifier) f.left =
      ((Over.pullback F).map f).left ⋙ (grothendieckIsoPullback hF X').inv := by
    have hsq_hom :
        ((Over.pullback F).map f).left ≫ (grothendieckIsoPullback hF X').inv =
        ((grothendieckIsoPullback hF X).inv ⋙
            map (eqToHom (by rw [← Functor.assoc, e1]))) ⋙
          pre (X'.hom ⋙ hF.splitIsofibration.classifier) f.left := by
      simp only [Over.pullback_map_left]
      rw [CategoryTheory.Iso.comp_inv_eq (α := grothendieckIsoPullback hF X')]
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, Category.assoc]
        simp only [Grpd.comp_eq_comp]
        rw [Functor.assoc, Functor.assoc, grothendieckIsoPullback_comp_hom_comp_fst]
        have h_eq : X.hom ⋙ hF.splitIsofibration.classifier =
            f.left ⋙ X'.hom ⋙ hF.splitIsofibration.classifier := by
          rw [← Functor.assoc, e1]
        have hf₁ : pre (X'.hom ⋙ hF.splitIsofibration.classifier) f.left ⋙
            Functor.Groupoidal.forget = Functor.Groupoidal.forget ⋙ f.left :=
          pre_comp_forget _ _
        have hf₂ : map (eqToHom h_eq) ⋙ Functor.Groupoidal.forget =
            Functor.Groupoidal.forget :=
          map_forget _
        have hf₃ : (grothendieckIsoPullback hF X).inv ⋙ Functor.Groupoidal.forget =
            Limits.pullback.fst X.hom F :=
          grothendieckIsoPullback_inv_comp_forget hF X
        exact ((congrArg (· ⋙ f.left)
          ((congrArg ((grothendieckIsoPullback hF X).inv ⋙ ·) hf₂).trans hf₃)).symm).trans
          (congrArg (((grothendieckIsoPullback hF X).inv ⋙
            map (eqToHom h_eq)) ⋙ ·) hf₁).symm
      · rw [Limits.pullback.lift_snd, Category.assoc]
        simp only [Grpd.comp_eq_comp]
        rw [Functor.assoc, Functor.assoc, grothendieckIsoPullback_comp_hom_comp_snd]
        have hsnd' : (grothendieckIsoPullback hF X).inv ⋙
            (pre hF.splitIsofibration.classifier X.hom ⋙ hF.grothendieckClassifierIso.hom) =
            Limits.pullback.snd X.hom F := by
          have hinv : (grothendieckIsoPullback hF X).inv ⋙
              (grothendieckIsoPullback hF X).hom = 𝟭 _ :=
            (grothendieckIsoPullback hF X).inv_hom_id
          rw [← grothendieckIsoPullback_comp_hom_comp_snd hF X, ← Functor.assoc,
            hinv, Functor.id_comp]
        have hpre := map_eqToHom_comp_pre hF.splitIsofibration.classifier X'.hom f.left X.hom e1
        exact ((congrArg
          ((grothendieckIsoPullback hF X).inv ⋙ · ⋙ hF.grothendieckClassifierIso.hom)
          hpre).trans hsnd').symm
    exact ((Grpd.comp_eq_comp _ _).symm.trans hsq_hom).symm
  rw [heq_fun]
  have congr_left :
      ∀ (G₁ : ∫ X'.hom ⋙ hF.splitIsofibration.classifier ⥤
          ∫ (pushforward.strictifyClovenIsofibration
            hF.splitIsofibration hG.splitIsofibration).classifier)
        (G₂ : ∫ (pushforward.strictifyClovenIsofibration
            hF.splitIsofibration hG.splitIsofibration).classifier ⥤ C),
        (grothendieckIsoPullback hF X).inv ⋙
            ((map (eqToHom (by rw [← Functor.assoc, e1])) ⋙
              pre (X'.hom ⋙ hF.splitIsofibration.classifier) f.left ⋙ G₁) ⋙ G₂) =
          ((Over.pullback F).map f).left ⋙
            ((grothendieckIsoPullback hF X').inv ⋙ G₁ ⋙ G₂) := by
    intro G₁ G₂
    change (((grothendieckIsoPullback hF X).inv ⋙
        map (eqToHom (by rw [← Functor.assoc, e1]))) ⋙
        pre (X'.hom ⋙ hF.splitIsofibration.classifier) f.left) ⋙ (G₁ ⋙ G₂) =
      (((Over.pullback F).map f).left ⋙ (grothendieckIsoPullback hF X').inv) ⋙ (G₁ ⋙ G₂)
    exact congrArg (· ⋙ (G₁ ⋙ G₂)) hsq
  exact congr_left _ _

/-- `pushforward hF hG` satisfies the universal property `IsPushforward`. -/
def pushforward_isPushforward {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F)
    {G : C ⟶ B} (hG : SplitIsofibration G) :
    CategoryTheory.IsPushforward F (Over.mk G) (pushforward hF hG) where
  homEquiv := pushforwardHomEquiv ..
  homEquiv_comp f g := pushforwardHomEquiv_comp hF hG f g

instance instHasPushforwardsSplitIsofibration :
    SplitIsofibration.{u, u}.HasPushforwards SplitIsofibration.{u, u} where
  hasPushforwardsAlong _ hF := {
    hasPushforward _ hG := {
      has_representation := ⟨pushforward hF hG, ⟨pushforward_isPushforward hF hG⟩⟩ } }

/-- Any pushforward along a split isofibration is isomorphic to the chosen `pushforward`. -/
def isoPushforwardOfIsPushforward {B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F)
    (G : Over B) (hG : SplitIsofibration G.hom) (G' : Over A)
    (h : CategoryTheory.IsPushforward F G G') : G' ≅ pushforward hF hG :=
  CategoryTheory.Functor.RepresentableBy.uniqueUpToIso
    (F := (Over.pullback F).op ⋙ yoneda.obj G)
    h
    ({ homEquiv := pushforwardHomEquiv ..
       homEquiv_comp f g := by apply pushforwardHomEquiv_comp .. })

theorem splitIsofibration_pushforward {C B A : Grpd.{u, u}} {F : B ⟶ A} (hF : SplitIsofibration F)
    {G : C ⟶ B} (hG : SplitIsofibration G) :
    SplitIsofibration (pushforwardHom hF hG) :=
  have hsp : (Functor.ClovenIsofibration.forget
      (GroupoidModel.FunctorOperation.pi hF.splitIsofibration.classifier
        (pushforward.strictifyClovenIsofibration
          hF.splitIsofibration hG.splitIsofibration).classifier)).IsSplit :=
    inferInstance
  ⟨Functor.ClovenIsofibration.forget _, hsp⟩

/--
1. Any pushforward is isomorphic to a chosen pushforward.
2. Split isofibrations are stable under isomorphism.
3. The chosen pushforward is a split isofibration (`splitIsofibration_pushforward`).
-/
instance instIsStableUnderPushforwardsSplitIsofibration :
    SplitIsofibration.{u, u}.IsStableUnderPushforwards SplitIsofibration.{u, u} where
  of_isPushforward F hF :=
    { of_isPushforward G hG P h := by
        have p : Over.mk P ≅ Grpd.pushforward hF hG :=
          isoPushforwardOfIsPushforward hF (Over.mk G) hG (Over.mk P) h
        have : IsIso p.hom.left := Functor.map_isIso (Over.forget _) p.hom
        change SplitIsofibration (Over.mk P).hom
        rw [← Over.w p.hom]
        exact MorphismProperty.RespectsIso.precomp SplitIsofibration p.hom.left
          (pushforwardHom hF hG) (splitIsofibration_pushforward hF hG) }

instance instHasPullbacksSplitIsofibration : SplitIsofibration.{u, u}.HasPullbacks := inferInstance

instance instClanSplitIsofibration : Clan SplitIsofibration.{u, u} := ⟨⟩

instance instPiClanSplitIsofibration : PiClan SplitIsofibration.{u, u} := ⟨⟩

end

end Grpd

end CategoryTheory
end
