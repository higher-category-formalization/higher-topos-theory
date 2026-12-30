module

public import HigherToposTheory.Chapter3.MarkedPresheafCofreeProductFamilies
public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {B : SmallSimplicialCategory.{u}} (W : MarkedSSet.{u}) (G : MarkedSimplicialPresheafDiagram B)

local notation "D" => MarkedSimplicialPresheafDiagram B

local instance : HasLimitsOfShape WalkingParallelPair D := hasLimitsOfShape_of_markedValues

private def scalarCotensorValues : D :=
  cofreeProductFamilyObject (fun x : B ↦ x) (fun _ ↦ ihom W) G.value

private def scalarCotensorActions : D :=
  cofreeProductFamilyObject (fun b : B × B ↦ b.2) (fun b ↦ ihom (sharpHom b.1 b.2) ⋙ ihom W)
    (fun b ↦ G.value b.1)

private def scalarCotensorValueFamily (F : D) :
    (F ⟶ scalarCotensorValues W G) ≃ (∀ x : B, W ⊗ F.value x ⟶ G.value x) :=
  cofreeProductFamilyEquiv (fun x : B ↦ x) (fun _ ↦ tensorLeft W) (fun _ ↦ ihom W)
    (fun _ ↦ ihom.adjunction W) G.value F

private def scalarCotensorActionFamily (F : D) :
    (F ⟶ scalarCotensorActions W G) ≃
      (∀ b : B × B, sharpHom b.1 b.2 ⊗ (W ⊗ F.value b.2) ⟶ G.value b.1) :=
  cofreeProductFamilyEquiv (fun b : B × B ↦ b.2)
    (fun b ↦ tensorLeft W ⋙ tensorLeft (sharpHom b.1 b.2))
    (fun b ↦ ihom (sharpHom b.1 b.2) ⋙ ihom W)
    (fun b ↦ (ihom.adjunction W).comp (ihom.adjunction (sharpHom b.1 b.2)))
    (fun b ↦ G.value b.1) F

private theorem scalarCotensorValueFamily_precomp {F F' : D} (f : F ⟶ F')
    (p : F' ⟶ scalarCotensorValues W G) (x : B) :
    scalarCotensorValueFamily W G F (f ≫ p) x =
      W ◁ component f x ≫ scalarCotensorValueFamily W G F' p x :=
  cofreeProductFamilyEquiv_precomp (fun x : B ↦ x) (fun _ ↦ tensorLeft W) (fun _ ↦ ihom W)
    (fun _ ↦ ihom.adjunction W) G.value f p x

private theorem scalarCotensorActionFamily_precomp {F F' : D} (f : F ⟶ F')
    (p : F' ⟶ scalarCotensorActions W G) (b : B × B) :
    scalarCotensorActionFamily W G F (f ≫ p) b =
      sharpHom b.1 b.2 ◁ (W ◁ component f b.2) ≫ scalarCotensorActionFamily W G F' p b :=
  cofreeProductFamilyEquiv_precomp (fun b : B × B ↦ b.2)
    (fun b ↦ tensorLeft W ⋙ tensorLeft (sharpHom b.1 b.2))
    (fun b ↦ ihom (sharpHom b.1 b.2) ⋙ ihom W)
    (fun b ↦ (ihom.adjunction W).comp (ihom.adjunction (sharpHom b.1 b.2)))
    (fun b ↦ G.value b.1) f p b

private def scalarCotensorSourceFace : scalarCotensorValues W G ⟶ scalarCotensorActions W G :=
  (scalarCotensorActionFamily W G _).symm fun b ↦
    (markedScalarDiagram W (scalarCotensorValues W G)).action b.1 b.2 ≫
      scalarCotensorValueFamily W G _ (𝟙 _) b.1

private def scalarCotensorTargetFace : scalarCotensorValues W G ⟶ scalarCotensorActions W G :=
  (scalarCotensorActionFamily W G _).symm fun b ↦
    sharpHom b.1 b.2 ◁ scalarCotensorValueFamily W G _ (𝟙 _) b.2 ≫ G.action b.1 b.2

private theorem scalarCotensorSourceFace_family {F : D} (f : F ⟶ scalarCotensorValues W G) (b : B × B) :
    scalarCotensorActionFamily W G F (f ≫ scalarCotensorSourceFace W G) b =
      (markedScalarDiagram W F).action b.1 b.2 ≫ scalarCotensorValueFamily W G F f b.1 := by
  let Q := scalarCotensorValues W G
  let t := scalarCotensorValueFamily W G Q (𝟙 Q)
  have h := scalarCotensorValueFamily_precomp W G f (𝟙 Q) b.1
  rw [Category.comp_id] at h
  have hz := congrFun ((scalarCotensorActionFamily W G Q).apply_symm_apply
    (fun b ↦ (markedScalarDiagram W Q).action b.1 b.2 ≫ t b.1)) b
  rw [scalarCotensorActionFamily_precomp, show scalarCotensorActionFamily W G Q
    (scalarCotensorSourceFace W G) b = _ from hz, ← Category.assoc, h, ← Category.assoc]
  have hn := marked_component_action (markedScalarMap W f) b.1 b.2
  rw [markedScalarMap_component, markedScalarMap_component] at hn
  exact congrArg (· ≫ t b.1) hn.symm

private theorem scalarCotensorTargetFace_family {F : D} (f : F ⟶ scalarCotensorValues W G) (b : B × B) :
    scalarCotensorActionFamily W G F (f ≫ scalarCotensorTargetFace W G) b =
      sharpHom b.1 b.2 ◁ scalarCotensorValueFamily W G F f b.2 ≫ G.action b.1 b.2 := by
  let Q := scalarCotensorValues W G
  let t := scalarCotensorValueFamily W G Q (𝟙 Q)
  have h := scalarCotensorValueFamily_precomp W G f (𝟙 Q) b.2
  rw [Category.comp_id] at h
  have hz := congrFun ((scalarCotensorActionFamily W G Q).apply_symm_apply
    (fun b ↦ sharpHom b.1 b.2 ◁ t b.2 ≫ G.action b.1 b.2)) b
  rw [scalarCotensorActionFamily_precomp, show scalarCotensorActionFamily W G Q
    (scalarCotensorTargetFace W G) b = _ from hz, ← Category.assoc, ← whiskerLeft_comp, ← h]

/-- The actual marked cotensor consists of the original component families
that commute with every original label action. -/
def markedScalarCotensor : D :=
  equalizer (scalarCotensorSourceFace W G) (scalarCotensorTargetFace W G)

private theorem scalarCotensorEqualize_iff {F : D} (f : F ⟶ scalarCotensorValues W G) :
    f ≫ scalarCotensorSourceFace W G = f ≫ scalarCotensorTargetFace W G ↔
    ∀ x y : B, (markedScalarDiagram W F).action x y ≫ scalarCotensorValueFamily W G F f x =
      sharpHom x y ◁ scalarCotensorValueFamily W G F f y ≫ G.action x y := by
  let E := scalarCotensorActionFamily W G F
  constructor
  · intro h x y
    exact (scalarCotensorSourceFace_family W G f (x, y)).symm.trans
      ((congrArg (fun p ↦ E p (x, y)) h).trans (scalarCotensorTargetFace_family W G f (x, y)))
  · intro h
    apply E.injective
    funext b
    exact (scalarCotensorSourceFace_family W G f b).trans
      ((h b.1 b.2).trans (scalarCotensorTargetFace_family W G f b).symm)

/-- This pointwise cofree construction represents the original marked
scalar adjunction. -/
def markedScalarCotensorHomEquiv (F : D) :
    ((markedScalarFunctor W).obj F ⟶ G) ≃ (F ⟶ markedScalarCotensor W G) where
  toFun f := by
    let E := scalarCotensorValueFamily W G F
    let p := E.symm fun x ↦ component f x
    have hp (x : B) : E p x = component f x := congrFun (E.apply_symm_apply _) x
    refine equalizer.lift p ((scalarCotensorEqualize_iff W G p).2 ?_)
    intro x y
    change (markedScalarDiagram W F).action x y ≫ E p x =
      sharpHom x y ◁ E p y ≫ G.action x y
    rw [hp x, hp y]
    exact marked_component_action f x y
  invFun f := by
    let p := f ≫ equalizer.ι (scalarCotensorSourceFace W G) (scalarCotensorTargetFace W G)
    have h : p ≫ scalarCotensorSourceFace W G = p ≫ scalarCotensorTargetFace W G := by
      exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (equalizer.condition _ _)).trans
        (Category.assoc _ _ _).symm)
    exact ofMarkedComponents (scalarCotensorValueFamily W G F p)
      ((scalarCotensorEqualize_iff W G p).1 h)
  left_inv f := by
    apply marked_component_ext
    intro x
    let E := scalarCotensorValueFamily W G F
    let p := E.symm fun x ↦ component f x
    change component (ofMarkedComponents (E (_ ≫ equalizer.ι _ _)) _) x = component f x
    rw [component_ofMarkedComponents, equalizer.lift_ι]
    exact congrFun (E.apply_symm_apply _) x
  right_inv f := by
    apply equalizer.hom_ext
    rw [equalizer.lift_ι]
    let E := scalarCotensorValueFamily W G F
    apply E.injective
    rw [E.apply_symm_apply]
    funext x
    exact component_ofMarkedComponents _ _ x

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
