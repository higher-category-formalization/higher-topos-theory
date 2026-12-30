module

import HigherToposTheory.Chapter3.LeftConeClassifierReduction
import all Examples.LeftConeCofinalReduction

/-! The reduction to nerves of both conditions in the proof of HTT Proposition
3.3.4.2, (1) ⇔ (2), along the non-invertible left cofinal inclusion
`g : {0} ⊆ Δ¹` of the initial vertex.

The family `p` over `(Δ¹)◁` is the moving family of
`Examples/LeftConeCofinalReduction.lean`: its fiber over the cone point is a
point and its fibers over `Δ¹` are empty, and condition (2) fails for it. It
has an actual classifying diagram `χ : ((Δ¹)◁)↑ ⟶ Cat∞ᵒᵖ`. The restriction of
`χ` along `g◁` classifies the base change `p'` of `p` to `(Δ⁰)◁`, and `χ` is a
limit diagram exactly when this restriction is. -/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open LeftConeCofinalReductionExamples
open scoped Simplicial

namespace LeftConeClassifierReductionExamples

noncomputable section

-- The universe lift of the left cofinal inclusion `{0} ⊆ Δ¹` is left cofinal.
example : IsLeftCofinal ((SSet.uliftFunctor.{1, 0}).map g) :=
  isLeftCofinal_ulift isLeftCofinal_initialEndpoint

-- The moving family has a classifying diagram. Its restriction along `g◁`
-- classifies the base change, and condition (1) holds for one exactly when it
-- holds for the other.
example : ∃ χ : (SSet.uliftFunctor.{1, 0}).obj (simplicialLeftCone (Δ[1] : SSet.{0})) ⟶
      ambientOppositeCatInfinity.{0},
    ClassifiesCartesianFibration p χ ∧
      ClassifiesCartesianFibration p'
        ((SSet.uliftFunctor.{1, 0}).map (simplicialLeftConeFunctor.map g) ≫ χ) ∧
      (ClassifierLeftConeIsLimit χ ↔ ClassifierLeftConeIsLimit
        ((SSet.uliftFunctor.{1, 0}).map (simplicialLeftConeFunctor.map g) ≫ χ)) := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCartesianFibration hp
  exact ⟨χ, hχ, hχ.of_isPullback (IsPullback.of_hasPullback _ _),
    classifierLeftConeIsLimit_comp_iff_of_isLeftCofinal isLeftCofinal_initialEndpoint χ⟩

-- Condition (2) fails for the moving family, both over `(Δ¹)◁` and after the
-- reduction along `g`.
example : ¬ IsCartesianEquivalence (leftConeRestrictionInclusion p hp) ∧
    ¬ IsCartesianEquivalence (leftConeRestrictionInclusion p'
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)) := by
  rw [isCartesianEquivalence_leftConeRestrictionInclusion_iff,
    isCartesianEquivalence_leftConeRestrictionInclusion_iff]
  refine ⟨fun h ↦ not_three_p' ((absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal g
    isLeftCofinal_initialEndpoint p hp (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)).1 h), not_three_p'⟩

end

end LeftConeClassifierReductionExamples
