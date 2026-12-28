module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismComparisonNaturality
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismLocalClassReceiver
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismReversePaths
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.CompletedStrictMarkRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! Compare the two readbacks of the same strict marked path in the
refined target and append it to the original comparison naturality. -/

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
  (W : OriginalLocalizationPrismCharts P r)
  (v : b.obj.left ⟶ constantCoefficient K.obj) (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)

include P W in
private theorem prismStrictPath_refinedCoefficient :
    ((spacesHom (originalStageCoefficient M dM K b)).hom ≫
      (spacesHom (targetRefinement M dM K r)).hom).app (op ⦋0⦌) (originalComparisonStagePoint K b v) =
      (spacesHom (originalStageCoefficient M dM K a)).hom.app (op ⦋0⦌)
        (originalComparisonStagePoint K a (r.hom.left ≫ v)) :=
  (originalMiddlePrism_coefficientPoint P r W (originalComparisonStagePoint K b v)).trans
    (congrArg ((spacesHom (originalStageCoefficient M dM K a)).hom.app (op ⦋0⦌))
      (originalStageRefinement_point K r v))

private abbrev prismRefinedAugmentationPoint_eq
    (x : (spaces.vertexEquiv (largeTarget M dM (X := X) K)).obj _⦋0⦌) :=
  congrArg (fun f => f.app (op ⦋0⦌) x) (targetRefinement_augmentation M dM K r)

variable (s : PrismStrictStageEdge M dM K b v g)
  (s' : PrismStrictStageEdge M dM K a (r.hom.left ≫ v) g)

private abbrev prismStrictPathLowerData :=
  prismEdgeCastWithSimplex
    ((prismNativeStrictPath M dM K b v g s).map (prismTargetMap (M := M) (dM := dM) (K := K) r)) rfl
    (prismRefinedAugmentationPoint_eq r (prismGlobalPoint M dM K g))

private abbrev prismStrictPathLower := (prismStrictPathLowerData r v g s).val

private abbrev prismStrictPathUpperData :=
  prismEdgeCastWithSimplex (prismNativeStrictPath M dM K a (r.hom.left ≫ v) g s')
    (prismStrictPath_refinedCoefficient P r W v).symm rfl

private abbrev prismStrictPathUpper := (prismStrictPathUpperData P r W v g s').val

private abbrev PrismStrictMarkRestriction :=
  s'.edge = (s.map (simplicialPresheafMappingPrecomp (localCoefficient M dM K.obj) r.hom.left)).edge

set_option maxHeartbeats 200000 in
private theorem prismStrictPathLower_eq_upper (hs : PrismStrictMarkRestriction r v g s s') :
    prismStrictPathLower r v g s = prismStrictPathUpper P r W v g s' := by
  apply Edge.ext
  let ρ := prismTargetMap (M := M) (dM := dM) (K := K) r
  have h₀ := congrArg (fun z => ρ.app (op ⦋1⦌) z) (prismNativeStrictPath_edge M dM K b v g s)
  have h₁ := completedStrictMarkRefinement M dM K r s s' hs
  have h₂ := prismNativeStrictPath_edge M dM K a (r.hom.left ≫ v) g s'
  exact (prismStrictPathLowerData r v g s).property.trans
    (h₀.trans (h₁.trans (h₂.symm.trans (prismStrictPathUpperData P r W v g s').property.symm)))

set_option maxHeartbeats 220000 in
private theorem originalPrismReverse_naturality_with_mark
    (H₀ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (H₁ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (i₀ : OriginalPrismStageInverseClass (P.stage b).mateAugmentation (P.stage b).unitDiagonal H₀)
    (i₁ : OriginalPrismStageInverseClass (P.stage a).mateAugmentation (P.stage a).unitDiagonal H₁)
    (hs : PrismStrictMarkRestriction r v g s s') :
    prismAugmentedMove (m := m) r (originalComparisonStagePoint K b v) ≫
      (homMk (prismReverseUpper P r W (originalComparisonStagePoint K b v) H₁) ≫
        homMk (prismStrictPathUpper P r W v g s')) =
      homMk (prismReverseLower r (originalComparisonStagePoint K b v) H₀) ≫ homMk (prismStrictPathLower r v g s) := by
  have h := originalPrismReverse_naturality P r W (originalComparisonStagePoint K b v) H₀ H₁ i₀ i₁
  rw [← Category.assoc, h, prismStrictPathLower_eq_upper P r W v g s s' hs]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
