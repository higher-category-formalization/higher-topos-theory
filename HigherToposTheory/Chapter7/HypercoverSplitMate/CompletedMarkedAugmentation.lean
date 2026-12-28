module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations

/-! Restriction on the literal completed replacement mapping complexes,
with its strict equation on the original augmentation. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero LocalModelStructure HypercoverIndex
open CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev liftValue := SSet.uliftFunctor.{u + 1, u}
private abbrev G := localCoefficient M dM K.obj
private abbrev localChart (a : Index (ObjectClass.split J X)) := kanLiftChart (largeLocalDiagram_stage M dM K a)
private abbrev localStageLarge (a : Index (ObjectClass.split J X)) :=
  (spaces.vertexEquiv (originalPrismLocalVertex M dM K a)).obj
private abbrev globalChart :=
  (liftedSpaceValueIso (augmentationValue (G M dM K) X)).inv

private theorem originalStageAugmentation_completed (a : Index (ObjectClass.split J X)) :
    globalChart (X := X) M dM K ≫ (spacesHom (originalStageAugmentation M dM K a)).hom =
      liftValue.map (exInfinity.map (simplicialPresheafMappingPrecomp (G M dM K) a.obj.hom)) ≫
        localChart M dM K a := by
  apply kanLiftChart_edge _ rfl (largeLocalDiagram_stage M dM K a) _ _
    _ (stageAugmentation_edge M dM K a)
  erw [liftedVertical_point (augmentationTransformation (A := ObjectClass.split J X) (G M dM K))
    (op (complete a)), augmentationTransformation_app]
  rfl

/-- The strict original restriction after completion and the actual Book
stage coordinate change. -/
private def completedMarkedRestriction {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    localStageLarge M dM K b ⟶ localStageLarge M dM K a :=
  inv (localChart M dM K b) ≫
    liftValue.map (exInfinity.map (simplicialPresheafMappingPrecomp (G M dM K) r.hom.left)) ≫
      localChart M dM K a

/-- The completed strict restriction reads the literal raw precomposition
in every simplicial degree. -/
private theorem completedMarkedRestriction_raw {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    rawLocalStage M dM K b ≫ completedMarkedRestriction M dM K r =
      liftValue.map (simplicialPresheafMappingPrecomp (G M dM K) r.hom.left) ≫
        rawLocalStage M dM K a := by
  let f := simplicialPresheafMappingPrecomp (G M dM K) r.hom.left
  change (liftValue.map (exInfinityUnit.app _) ≫ localChart M dM K b) ≫
       (inv (localChart M dM K b) ≫ liftValue.map (exInfinity.map f) ≫ localChart M dM K a) =
    liftValue.map f ≫ (liftValue.map (exInfinityUnit.app _) ≫ localChart M dM K a)
  rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp,
    ← exInfinityUnit.naturality, Functor.map_comp, Category.assoc]
  rfl

/-- The original augmentation commutes strictly with the completed
restriction, through the original global and local Kan charts. -/
private theorem completedMarkedRestriction_augmentation {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (spacesHom (originalStageAugmentation M dM K b)).hom ≫ completedMarkedRestriction M dM K r =
      (spacesHom (originalStageAugmentation M dM K a)).hom := by
  apply (cancel_epi (globalChart (X := X) M dM K)).1
  rw [← Category.assoc, originalStageAugmentation_completed, originalStageAugmentation_completed]
  let f := simplicialPresheafMappingPrecomp (G M dM K) r.hom.left
  let g := simplicialPresheafMappingPrecomp (G M dM K) b.obj.hom
  have h : g ≫ f = simplicialPresheafMappingPrecomp (G M dM K) a.obj.hom := by
    rw [← simplicialPresheafMappingPrecomp_comp]
    exact congrArg (simplicialPresheafMappingPrecomp (G M dM K)) r.hom.w
  change (liftValue.map (exInfinity.map g) ≫ localChart M dM K b) ≫
      (inv (localChart M dM K b) ≫ liftValue.map (exInfinity.map f) ≫ localChart M dM K a) = _
  rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, h]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
