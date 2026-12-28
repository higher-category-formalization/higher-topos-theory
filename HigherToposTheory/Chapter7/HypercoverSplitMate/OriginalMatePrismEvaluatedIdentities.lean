module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismEvaluatedIdentities
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismConstantSquares
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismConstantSides
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates

/-! The constant faces evaluate to the identities based at the actual
source vertices of the original prism squares. -/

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
  (W : OriginalLocalizationPrismCharts P r)

set_option maxHeartbeats 160000 in
private theorem originalMatePrism_evaluatedIdentities
    (p : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌) :
    let H := nativeOriginalMatePrism P r
    let B₀ := nativePrismSquareAt H 2 W.mateSource W.mateTarget p
    let B₁ := nativePrismSquareAt H 1 W.mateSource W.mateTarget p
    let B₂ := nativePrismSquareAt H 0 W.mateSource W.mateTarget p
    B₀.g.edge = (Edge.id B₀.b).edge ∧ B₁.g.edge = (Edge.id B₁.b).edge ∧
      B₁.k.edge = (Edge.id B₁.c).edge ∧ B₂.k.edge = (Edge.id B₂.c).edge := by
  obtain ⟨c₀, c₁, c₂, c₃⟩ := originalMatePrism_constantSides P r
  let F := nativePrismEvaluationAt (nativeOriginalMatePrism P r) W.mateSource W.mateTarget p
  have h (k : Fin 3) := nativePrismSquareAt_sides (nativeOriginalMatePrism P r) k W.mateSource W.mateTarget p
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact evaluatedConstantInterval_eq_id F
      (@prismEndpointSide prismEvaluationEnrichment (nativeOriginalMatePrism P r) 2 0 1)
      c₀ _ (h 2).2.1
  · exact evaluatedConstantInterval_eq_id F
      (@prismEndpointSide prismEvaluationEnrichment (nativeOriginalMatePrism P r) 1 0 1)
      c₁ _ (h 1).2.1
  · exact evaluatedConstantInterval_eq_id F
      (@prismEndpointSide prismEvaluationEnrichment (nativeOriginalMatePrism P r) 1 1 1)
      c₂ _ (h 1).2.2.2
  · exact evaluatedConstantInterval_eq_id F
      (@prismEndpointSide prismEvaluationEnrichment (nativeOriginalMatePrism P r) 0 1 1)
      c₃ _ (h 0).2.2.2

end

end HigherToposTheory.HoyoisEquivalenceRecognition
