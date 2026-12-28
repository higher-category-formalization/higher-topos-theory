module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismConstantSides

/-! Specify exactly which evaluated sides of the two original prisms
are identities, before applying the native path class formulas. -/

open CategoryTheory Opposite SSet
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

private theorem originalMiddlePrism_constantSides :
    let H := nativeOriginalMiddlePrism P r
    (∃ c, @prismEndpointSide prismEvaluationEnrichment H 2 0 0 = SSet.const c) ∧
    (∃ c, @prismEndpointSide prismEvaluationEnrichment H 1 1 1 = SSet.const c) ∧
    (∃ c, @prismEndpointSide prismEvaluationEnrichment H 0 1 0 = SSet.const c) := by
  obtain ⟨c₀, hc₀⟩ := localizationPrism_coefficientSides M dM K P.T P.coefficient_eq r 1
  obtain ⟨c₁, hc₁⟩ := localizationPrism_coefficientSides M dM K P.T P.coefficient_eq r 0
  exact ⟨prismEndpointSide_constant_of_lateralStrict P.T r 2 1 1 c₀ hc₀,
    prismEndpointSide_constant_of_lateralDegenerate P.T r 2 2 1
      (localizationPrism_unitSides K P.T P.unit_eq r).2,
    prismEndpointSide_constant_of_lateralStrict P.T r 2 1 0 c₁ hc₁⟩

private theorem originalMatePrism_constantSides :
    let H := nativeOriginalMatePrism P r
    (∃ c, @prismEndpointSide prismEvaluationEnrichment H 2 0 1 = SSet.const c) ∧
    (∃ c, @prismEndpointSide prismEvaluationEnrichment H 1 0 1 = SSet.const c) ∧
    (∃ c, @prismEndpointSide prismEvaluationEnrichment H 1 1 1 = SSet.const c) ∧
    (∃ c, @prismEndpointSide prismEvaluationEnrichment H 0 1 1 = SSet.const c) := by
  obtain ⟨c₀, hc₀⟩ := localizationPrism_augmentationSides M dM K P.T P.augmentation_eq r 1
  obtain ⟨c₁, hc₁⟩ := localizationPrism_augmentationSides M dM K P.T P.augmentation_eq r 0
  exact ⟨prismEndpointSide_constant_of_lateralStrict P.T r 0 0 1 c₀ hc₀,
    prismEndpointSide_constant_of_lateralStrict P.T r 0 0 0 c₁ hc₁,
    prismEndpointSide_constant_of_lateralDegenerate P.T r 0 2 1
      (localizationPrism_mateSides M dM K P.T P.mate_eq r 1),
    prismEndpointSide_constant_of_lateralDegenerate P.T r 0 2 0
      (localizationPrism_mateSides M dM K P.T P.mate_eq r 0)⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
