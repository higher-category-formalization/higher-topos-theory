module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismInverseClassTransport
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! The inverse paths at the two original stages, in the one refined
target and with the endpoint casts used by the forward prism comparison. -/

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
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
  (P : SplitMatePrismData M dM K m) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
  (W : OriginalLocalizationPrismCharts P r) (p : (originalPrismSourceStage K b).obj _⦋0⦌)

private abbrev OriginalPrismCompletedCylinder (i : Index (ObjectClass.split J X)) :=
  SSet.Homotopy ((spacesHom (originalComponentLeg K i)).hom ≫ (spacesHom m).hom ≫
    (spacesHom (originalStageAugmentation M dM K i)).hom)
    (spacesHom (originalStageCoefficient M dM K i)).hom

private abbrev prismReverseLowerData
    (H : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b) :=
  prismEdgeCastWithSimplex
    ((SliceClassification.homEdge H p).map (prismTargetMap (M := M) (dM := dM) (K := K) r))
    (prismMatePath₀At_target (m := m) r (originalPrismAnchorSourceImage (K := K) (b := b) p)) rfl

private abbrev prismReverseLower
    (H : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b) :=
  (prismReverseLowerData r p H).val

private abbrev prismReverseUpper
    (H : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a) :=
  (SliceClassification.homEdge H (prismRefinedPoint (K := K) r p)).ofEq rfl
    (originalMiddlePrism_coefficientPoint P r W p).symm

private theorem originalPrismReverseLower_inverse
    (H : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (h : OriginalPrismStageInverseClass (P.stage b).mateAugmentation (P.stage b).unitDiagonal H) :
    homMk (prismReverseLower r p H) ≫ homMk (prismMiddlePath₀ P r p) ≫
      homMk (prismMatePath₀ P r p) = 𝟙 _ :=
  prismInverseClass_map (prismTargetMap (M := M) (dM := dM) (K := K) r)
    (SliceClassification.homEdge H p)
    (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage b).unitDiagonal) p)
    (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage b).mateAugmentation)
      (originalPrismAnchorSourceImage (K := K) (b := b) p))
    (prismMatePath₀At_target (m := m) r (originalPrismAnchorSourceImage (K := K) (b := b) p)) (h p)

private theorem originalPrismReverseUpper_inverse
    (H : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (h : OriginalPrismStageInverseClass (P.stage a).mateAugmentation (P.stage a).unitDiagonal H) :
    homMk (prismReverseUpper P r W p H) ≫ homMk (prismMiddlePath₁ P r W p) ≫
      homMk (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage a).mateAugmentation)
        ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (prismRefinedPoint (K := K) r p))) = 𝟙 _ :=
  prismInverseClass_middle (SliceClassification.homEdge H (prismRefinedPoint (K := K) r p))
    (prismMiddlePath₁BeforeCast P r p)
    (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage a).mateAugmentation)
      ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (prismRefinedPoint (K := K) r p)))
    (originalMiddlePrism_coefficientPoint P r W p).symm (h (prismRefinedPoint (K := K) r p))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
