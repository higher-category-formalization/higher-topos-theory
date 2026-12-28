module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismAugmentationLoopCoordinates
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

/-! Read a native marked loop in the original raw stage. The whole
comparison and strict simplices specify the readback. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}}
  {hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  (a : Index (ObjectClass.split J X))
  (v : a.obj.left ⟶ constantCoefficient K.obj) (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)

private abbrev m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K

private abbrev prismCompletedRawCoefficientPoint :=
  (rawLocalStage M dM K a).app (op ⦋0⦌) (ULift.up (prismRawCoefficientPoint M dM K a v))

set_option maxHeartbeats 250000 in
private theorem originalPrismRawAugmentationLoop_iff
    (F : OriginalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a)
    (e : PrismStrictStageEdge M dM K a v g)
    (sRaw : Edge (prismCompletedRawCoefficientPoint (M := M) (dM := dM) (K := K) a v)
      ((spacesHom (originalStageAugmentation M dM K a)).hom.app (op ⦋0⦌) (prismGlobalPoint M dM K g)))
    (he : sRaw.edge = (prismNativeStrictPath M dM K a v g e).edge)
    {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (t : Edge (prismGlobalPoint M dM K g) ((spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom.app (op ⦋0⦌) z))
    (s : Edge ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (originalComparisonStagePoint K a v)) z) :
    letI := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
    PrismAugmentationLoop (spacesHom (originalStageAugmentation M dM K a)).hom t (s.map (spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom)
        (homMk (SliceClassification.homEdge F.raw (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v))) ≫
          homMk sRaw) ↔
      PrismAugmentationLoop (spacesHom (originalStageAugmentation M dM K a)).hom t (s.map (spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom)
        (homMk (SliceClassification.homEdge F.completed (originalComparisonStagePoint K a v)) ≫
          homMk (prismNativeStrictPath M dM K a v g e)) := by
  let hKan := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
  exact prismAugmentationLoop_same_path_simplices (spacesHom (originalStageAugmentation M dM K a)).hom
    t (s.map (spacesHom (m (J := J) (X := X) (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw))).hom) (SliceClassification.homEdge F.raw
      (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v)))
    (SliceClassification.homEdge F.completed (originalComparisonStagePoint K a v))
    sRaw (prismNativeStrictPath M dM K a v g e)
    (originalPrismRawComparison_point (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a F v) he

end

end HigherToposTheory.HoyoisEquivalenceRecognition
