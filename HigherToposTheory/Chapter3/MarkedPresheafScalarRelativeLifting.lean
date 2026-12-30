module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarParametrizedAdjunction
public import HigherToposTheory.Chapter3.AbsoluteMarkedPushoutProducts
import all HigherToposTheory.Chapter3.MarkedPresheafScalarParametrizedAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits MorphismProperty MonoidalCategory MonoidalClosed Opposite
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {D : SmallSimplicialCategory.{u}}
local notation "C" => MarkedSimplicialPresheafDiagram D

private def evaluatedScalarCotensorPullback {A B : MarkedSSet.{u}} (i : A ⟶ B) {X Y : C} (p : X ⟶ Y)
    (s : (markedScalarCotensorBifunctor (B := D)).PullbackObjObj i p) (x : D) :
    (@MonoidalClosed.internalHom MarkedSSet.{u} _ _ _).PullbackObjObj i ((evaluate x).map p) := by
  let E := evaluate x
  let : E.IsRightAdjoint := (freeMarkedEvaluationAdjunction x).isRightAdjoint
  let a := markedScalarCotensorEvaluationIso A x
  let b := markedScalarCotensorEvaluationIso B x
  have hf := a.hom.naturality p
  have hg := markedScalarCotensorEvaluationIso_parameter i x Y
  have hπf := congrArg E.map s.π_fst
  have hπs := congrArg E.map s.π_snd
  rw [E.map_comp] at hπf hπs
  refine
    { pt := E.obj s.pt
      fst := E.map s.fst ≫ a.hom.app X
      snd := E.map s.snd ≫ b.hom.app Y
      isPullback := ?_
      π := (b.app X).inv ≫ E.map s.π
      π_fst := ?_
      π_snd := ?_ }
  · exact (s.isPullback.map E).of_iso (Iso.refl _) (a.app X) (b.app Y) (a.app Y)
      (Category.id_comp _).symm (Category.id_comp _).symm hf hg
  · change b.inv.app X ≫ E.map s.π ≫ E.map s.fst ≫ a.hom.app X = (pre i).app (E.obj X)
    rw [← Category.assoc (E.map s.π), hπf]
    have h := markedScalarCotensorEvaluationIso_parameter i x X
    change E.map ((markedScalarCotensorBifunctor.map i.op).app X) ≫ a.hom.app X =
      b.hom.app X ≫ (pre i).app (E.obj X) at h
    rw [h, Iso.inv_hom_id_app_assoc]
  · change b.inv.app X ≫ E.map s.π ≫ E.map s.snd ≫ b.hom.app Y = (ihom B).map (E.map p)
    rw [← Category.assoc (E.map s.π), hπs]
    have h := b.hom.naturality p
    change E.map ((markedScalarCotensorBifunctor.obj (op B)).map p) ≫ b.hom.app Y =
      b.hom.app X ≫ (ihom B).map (E.map p) at h
    rw [h, Iso.inv_hom_id_app_assoc]

private theorem projectiveTrivialFibrations_scalarCotensorPullback
    {A B : MarkedSSet.{u}} (i : A ⟶ B) (hi : MarkedSSet.cofibrations i)
    {X Y : C} (p : X ⟶ Y) (hp : projectiveTrivialFibrations D p)
    (s : (markedScalarCotensorBifunctor (B := D)).PullbackObjObj i p) :
    projectiveTrivialFibrations D s.π := by
  intro x U V j hj
  let E := evaluate x
  let t := evaluatedScalarCotensorPullback i p s x
  let b := (markedScalarCotensorEvaluationIso B x).app X
  let e : Arrow.mk (E.map s.π) ≅ Arrow.mk t.π :=
    Arrow.isoMk b (Iso.refl _) (by
      change b.hom ≫ b.inv ≫ E.map s.π = E.map s.π ≫ 𝟙 _
      rw [b.hom_inv_id_assoc, Category.comp_id])
  apply (HasLiftingProperty.iff_of_arrow_iso_right j e).2
  let k : (curriedTensor MarkedSSet).PushoutObjObj i j := PushoutObjObj.ofHasPushout _ _ _
  let P := (absoluteCartesian_pushoutProduct k hi hj).1
  exact (ParametrizedAdjunction.hasLiftingProperty_iff MonoidalClosed.internalHomAdjunction₂ k t).1
    (hp x k.ι P)

/-- The original marked scalar tensor satisfies the relative
pushout-product lifting law for projective cofibrations. -/
theorem projectiveCofibrations_markedScalarPushoutProduct
    {A B : MarkedSSet.{u}} (i : A ⟶ B) (hi : MarkedSSet.cofibrations i)
    {U V : C} (j : U ⟶ V) (hj : projectiveCofibrations D j)
    (s : (markedScalarBifunctor (B := D)).PushoutObjObj i j) :
    projectiveCofibrations D s.ι := by
  intro X Y p hp
  let : HasLimitsOfShape WalkingCospan C := hasLimitsOfShape_of_markedValues
  let t : (markedScalarCotensorBifunctor (B := D)).PullbackObjObj i p :=
    PullbackObjObj.ofHasPullback _ _ _
  exact (ParametrizedAdjunction.hasLiftingProperty_iff markedScalarParametrizedAdjunction s t).2
    (hj t.π (projectiveTrivialFibrations_scalarCotensorPullback i hi p hp t))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
