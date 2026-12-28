module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismCanonicalRawLoop
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedLoopRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedTargetPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawStrictPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawRefinedLoop
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathRestriction
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedClassCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismAugmentationLoopCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths

/-! Choose one original comparison cylinder at each stage and use it across every strict refinement. -/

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

private abbrev m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K

set_option maxHeartbeats 500000 in
private theorem originalPrismRawLoop_refine :
    OriginalPrismMarkedLoopRefinement (J := J) (X := X) (M := M) (K := K)
      (dM := dM) (hMcof := hMcof) (hMw := hMw) := by
  let P := splitMatePrism (J := J) (X := X) M hMcof hMw dM K
  let hF (a : Index (ObjectClass.split J X)) :=
    (exists_originalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a).choose_spec
  intro a b r v g e₀ e₁ he z t q₀ q₁ hq h₀
  obtain ⟨W⟩ := exists_originalLocalizationPrismCharts P r (originalComparisonStagePoint K b v)
  exact originalPrism_refinedCanonicalRawLoop (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) P r W v g (markedStageComparison M hMcof hMw dM K b) (markedStageComparison M hMcof hMw dM K a) e₀ e₁
    (hF b) (hF a) he t q₀ q₁ hq h₀

end

end HigherToposTheory.HoyoisEquivalenceRecognition
