module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismLocalClassReceiver
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardClassReceiver
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardClasses
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMatePrismForwardClasses
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismReversePaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismHomotopyNaturality
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismPathCancellation
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import HigherToposTheory.Chapter6.AdjunctionCounits

/-! The checked original prism equations give comparison naturality. -/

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

private theorem originalPrismReverse_naturality
    (H₀ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (H₁ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (i₀ : OriginalPrismStageInverseClass (P.stage b).mateAugmentation (P.stage b).unitDiagonal H₀)
    (i₁ : OriginalPrismStageInverseClass (P.stage a).mateAugmentation (P.stage a).unitDiagonal H₁) :
    prismAugmentedMove (m := m) r p ≫ homMk (prismReverseUpper P r W p H₁) =
      homMk (prismReverseLower r p H₀) :=
  originalPrismReverse_naturality_of_classes P r W p H₀ H₁ i₀ i₁
    (originalMiddlePrism_classEquation P r W p) (originalMatePrism_classEquation P r W p)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
