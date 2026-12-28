module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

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

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private theorem evaluatedConstantInterval_eq_id
    {U : SSet.{u + 1}} {V : SSet.{u}} (F : U ⟶ L.obj V)
    (t : (Δ[1] : SSet.{u + 1}) ⟶ U) (h : ∃ c, t = SSet.const c)
    {x y : V _⦋0⦌} (e : Edge x y)
    (he : e.edge = (SSet.yonedaEquiv (t ≫ F)).down) :
    e.edge = (Edge.id x).edge := by
  apply edge_eq_id_of_constant_interval
  obtain ⟨c, rfl⟩ := h
  have h' : e.edge = (Edge.id (F.app (op ⦋0⦌) c).down).edge := by
    rw [he, SSet.const_comp, yonedaEquiv_const_path]
    rfl
  exact ⟨_, by rw [h', ← yonedaEquiv_const_path, Equiv.symm_apply_apply]⟩

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
  (P : SplitMatePrismData M dM K m) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
  (W : OriginalLocalizationPrismCharts P r)

set_option maxHeartbeats 160000 in
private theorem originalMiddlePrism_evaluatedIdentities
    (p : (originalPrismSourceStage K b).obj _⦋0⦌) :
    let H := nativeOriginalMiddlePrism P r
    let B₀ := nativePrismSquareAt H 2 W.middleSource W.middleTarget p
    let B₁ := nativePrismSquareAt H 1 W.middleSource W.middleTarget p
    let B₂ := nativePrismSquareAt H 0 W.middleSource W.middleTarget p
    B₀.h.edge = (Edge.id B₀.a).edge ∧ B₁.k.edge = (Edge.id B₁.c).edge ∧
      B₂.f.edge = (Edge.id B₂.a).edge := by
  obtain ⟨c₀, c₁, c₂⟩ := originalMiddlePrism_constantSides P r
  let F := nativePrismEvaluationAt (nativeOriginalMiddlePrism P r) W.middleSource W.middleTarget p
  have h (k : Fin 3) := nativePrismSquareAt_sides (nativeOriginalMiddlePrism P r) k
    W.middleSource W.middleTarget p
  refine ⟨?_, ?_, ?_⟩
  · exact evaluatedConstantInterval_eq_id F
      (@prismEndpointSide prismEvaluationEnrichment (nativeOriginalMiddlePrism P r) 2 0 0)
      c₀ _ (h 2).2.2.1
  · exact evaluatedConstantInterval_eq_id F
      (@prismEndpointSide prismEvaluationEnrichment (nativeOriginalMiddlePrism P r) 1 1 1)
      c₁ _ (h 1).2.2.2
  · exact evaluatedConstantInterval_eq_id F
      (@prismEndpointSide prismEvaluationEnrichment (nativeOriginalMiddlePrism P r) 0 1 0)
      c₂ _ (h 0).1

end

end HigherToposTheory.HoyoisEquivalenceRecognition
