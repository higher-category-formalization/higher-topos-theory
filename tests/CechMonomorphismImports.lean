module

import HigherToposTheory

/-! The monomorphism criteria in `Fun(Δ¹, C)` and the reduction of the first part of HTT
Proposition 6.2.3.4 are available through the Book root. The square `minSquare` and the edges
`CechTruncation.apexEdge` and `CechTruncation.baseEdge` unfold for a public caller. -/

open CategoryTheory MonoidalCategory MonoidalClosed HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

example {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    minSquare f = curry (MonomorphismCriteria.squareMin ≫ f) := rfl

example {K C : SSet.{u}}
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    CechTruncation.apexEdge Φ = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ := rfl

example {C : SSet.{u}} (W : AugmentedSimplicialObjectIn C) :
    W.decalage = nerveMap augmentedShift.{u} ≫ W := rfl

/-! The orientation of the shift: `[n] ↦ [n + 1]`, `[-1] ↦ [0]`, and the inclusion
`[n] ⟶ [n + 1]` is `Fin.castSucc`. -/

example (n : ℕ) :
    AugmentedSimplexCategory.shift.obj (WithInitial.of ⦋n⦌) = WithInitial.of ⦋n + 1⦌ := rfl

example : AugmentedSimplexCategory.shift.obj WithInitial.star = WithInitial.of ⦋0⦌ := rfl

example (n : ℕ) (i : Fin (n + 1)) :
    (AugmentedSimplexCategory.shiftInclusionApp (WithInitial.of ⦋n⦌)).toOrderHom i =
      i.castSucc := rfl

example : List Lean.Name :=
  [``MonomorphismCriteria.squareMin, ``minSquare, ``arrowCoherentSquare_minSquare,
    ``isCartesianEdge_minSquare_iff, ``isMonomorphism_of_isCartesianEdge_minSquare,
    ``isMonomorphism_iff_isCartesianEdge_minSquare, ``arrowVertexEquiv_yonedaEquiv_curry,
    ``arrowVertexEquiv_δ_comp, ``arrowVertexEdge_edge_eq, ``isIso_homMk_arrowVertexEdge_iff,
    ``isEquivalenceEdge_comp_arrowEndpoint_zero, ``arrowVertexEquiv_δ_zero_minSquare,
    ``arrowVertexEquiv_δ_one_minSquare, ``minSquare_comp_arrowEndpoint_one,
    ``isMonomorphism_of_isCartesianEdge, ``isEquivalenceEdge_source_iff_of_isCartesianEdge,
    ``isEquivalenceEdge_source_of_isCartesianEdge,
    ``isEquivalenceEdge_apex_of_isCartesianTransformation,
    ``isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero,
    ``CechTruncation.apexEdge, ``CechTruncation.baseEdge,
    ``CechTruncation.isMonomorphism_apexEdge_of_exists,
    ``isCartesianEdge_arrowTranspose_iff, ``arrowTranspose_comp_arrowEndpoint_one,
    ``arrowVertexEquiv_δ_zero_arrowTranspose, ``arrowVertexEquiv_δ_one_arrowTranspose,
    ``exists_isCartesianTransformation_extend,
    ``CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram,
    ``CechTruncation.isMonomorphism_apexEdge_of_isCartesianTransformation,
    ``CechTruncation.const_degreeVertex_zero_comp_inclusion,
    ``CechTruncation.joinEdge_degreeVertex_zero_augmentation,
    ``CechTruncation.baseEdge_degreeVertex_zero_eq,
    ``CechTruncation.baseEdge_degreeVertex_zero_eq_of_isCechNerveOf,
    ``simplicialOvercategoryVertexEquiv_overcategoryVertex,
    ``CechTruncation.apexEdgeToTarget, ``CechTruncation.apex_eq_overcategoryVertex,
    ``CechTruncation.isTruncatedObject_apex_iff,
    ``CechTruncation.isTruncatedObject_apex_of_isCechNerveOf,
    ``EndpointSimplexCategory.forget, ``AugmentedSimplexCategory.shift,
    ``AugmentedSimplexCategory.shiftInclusion, ``augmentedShift, ``augmentedShiftProjection,
    ``augmentedShiftArrowCurried, ``augmentedShiftArrow, ``augmentedEmptyIsTerminal,
    ``augmentedEdgeToEmpty, ``AugmentedSimplicialObjectIn.decalage,
    ``AugmentedSimplicialObjectIn.isGeometricRealization_decalage,
    ``AugmentedSimplicialObjectIn.decalageTransformation,
    ``AugmentedSimplicialObjectIn.decalageTransformation_comp_arrowEndpoint_one,
    ``AugmentedSimplicialObjectIn.decalageTransformation_comp_arrowEndpoint_zero,
    ``AugmentedSimplicialObjectIn.arrowVertexEquiv_decalageTransformation_augmentation,
    ``AugmentedSimplicialObjectIn.isCartesianTransformation_decalageTransformation_of_forall,
    ``CechTruncation.isTruncatedObject_apex_of_isCechNerveOf_of_forall,
    ``CechTruncation.isTruncation_of_isCechNerveOf_of_forall,
    ``CechTruncation.baseEdgeToTarget, ``CechTruncation.base_eq_overcategoryVertex,
    ``CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf]
