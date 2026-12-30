import HigherToposTheory.Chapter5.ClassifiedRightExactness
import HigherToposTheory.Chapter5.Filtered

/-!
Examples for HTT Remark 5.3.2.11 (`HigherToposTheory.Chapter5.ClassifiedRightExactness`). Run with
`lake env lean -DwarningAsError=true Examples/ClassifiedRightExactness.lean` after building the
Book.

The witness here is the walking span, the poset with a least element and two incomparable
elements above it. It differs from the discrete witness of the module in being connected.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace ClassifiedRightExactnessExamples

/-- The walking span. -/
abbrev Span : Type u := WithBot (PUnit.{u + 1} ⊕ PUnit.{u + 1})

theorem not_isKappaFiltered_span : ¬ IsKappaFiltered (nerve Span.{u}) Cardinal.aleph0.{v} := by
  rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro h
  have : Finite Span.{u} := inferInstanceAs (Finite (Option (PUnit.{u + 1} ⊕ PUnit.{u + 1})))
  obtain ⟨m, hm⟩ := h Set.univ (hasCardinalLT_of_finite _ _ le_rfl)
  have h₁ := hm (((Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1}) : Span)) trivial
  have h₂ := hm (((Sum.inr PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1}) : Span)) trivial
  induction m using WithBot.recBotCoe with
  | bot => exact absurd h₁ (WithBot.not_coe_le_bot _)
  | coe m =>
    rcases m with m | m
    · exact Sum.not_inr_le_inl (WithBot.coe_le_coe.1 h₂)
    · exact Sum.not_inl_le_inr (WithBot.coe_le_coe.1 h₁)

/-- The functor represented by the least element of the walking span classifies a right fibration
with filtered total space, but it is not right exact. -/
example :
    let F := rightFibrationClassifier (simplicialOvercategoryProjection
      (SSet.const (ComposableArrows.mk₀ (⊥ : Span.{u})) : (Δ[0] : SSet.{u}) ⟶ nerve Span.{u}))
    IsKappaFiltered (pullback F universalRightFibration.{u}.hom) Cardinal.aleph0.{u + 1} ∧
      ¬ IsRightExact F :=
  not_isKappaRightExact_classifier_pointOvercategory (C := nerve Span.{u})
    Cardinal.isRegular_aleph0 not_isKappaFiltered_span (ComposableArrows.mk₀ ⊥)

end ClassifiedRightExactnessExamples
