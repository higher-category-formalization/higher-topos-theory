module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.CompletedStrictMarkRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! A strict marked path in the exact native coefficient and augmentation
coordinates of the original prism. -/

open CategoryTheory Opposite SSet
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex HypercoverFiniteRefinement

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev PrismRawGlobal :=
  simplicialPresheafMappingSpace (representableSSet X) (localCoefficient M dM K.obj)

private abbrev prismGlobalPoint (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌) :=
  (rawReplacementToLarge (X := X) M dM K).app (op ⦋0⦌) (ULift.up g)

private abbrev prismRawCoefficientPoint (a : Index (ObjectClass.split J X))
    (v : a.obj.left ⟶ constantCoefficient K.obj) :=
  (simplicialPresheafMappingPostcomp a.obj.left (coefficientUnit M dM K.obj)).app
    (op ⦋0⦌) (simplicialPresheafMappingVertexEquiv _ _ v)

private abbrev prismRawRestrictionPoint (a : Index (ObjectClass.split J X)) (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌) :=
  (simplicialPresheafMappingPrecomp (localCoefficient M dM K.obj) a.obj.hom).app (op ⦋0⦌) g

private abbrev PrismStrictStageEdge (a : Index (ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
    (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌) :=
  Edge (prismRawCoefficientPoint M dM K a v) (prismRawRestrictionPoint M dM K a g)

private theorem prismStrictPath_source (a : Index (ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj) :
    (rawLocalStage M dM K a).app (op ⦋0⦌) (ULift.up (prismRawCoefficientPoint M dM K a v)) =
      (spacesHom (originalStageCoefficient M dM K a)).hom.app (op ⦋0⦌) (originalComparisonStagePoint K a v) :=
  (congrArg (fun f => f.app (op ⦋0⦌) (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v)))
    (originalStageCoefficient_raw M dM K a)).symm

private theorem prismStrictPath_target (a : Index (ObjectClass.split J X)) (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌) :
    (rawLocalStage M dM K a).app (op ⦋0⦌) (ULift.up (prismRawRestrictionPoint M dM K a g)) =
      (spacesHom (originalStageAugmentation M dM K a)).hom.app (op ⦋0⦌) (prismGlobalPoint M dM K g) :=
  (congrArg (fun f => f.app (op ⦋0⦌) (ULift.up g)) (originalStageAugmentation_raw M dM K a)).symm

private abbrev prismNativeStrictPath (a : Index (ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
    (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌) (s : PrismStrictStageEdge M dM K a v g) :=
  ((edgeULiftUp.{u + 1} s).map (rawLocalStage M dM K a)).ofEq
    (prismStrictPath_source M dM K a v) (prismStrictPath_target M dM K a g)

private abbrev prismNativeStrictPath_edge (a : Index (ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
    (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌) (s : PrismStrictStageEdge M dM K a v g) :=
  Edge.ofEq_edge ((edgeULiftUp.{u + 1} s).map (rawLocalStage M dM K a))
    (prismStrictPath_source M dM K a v) (prismStrictPath_target M dM K a g)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
