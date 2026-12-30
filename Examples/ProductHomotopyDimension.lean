module

import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.ProductHomotopyDimension
import Examples.GeometricMorphismHomotopyDimension
import all Examples.GeometricMorphismHomotopyDimension

/-!
# Examples for HTT 6.3.2.1 and 7.2.1.5

A product of copies of the ∞-topos of spaces has homotopy dimension exactly `0` if there is at least
one copy, for finite and infinite families, and homotopy dimension `-1` if there is none. The
theorem on products is applied in both directions, and its degree `-1` separates the two cases.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheoryExamples.ProductHomotopyDimension

open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension

/-- `∏ₙ spaces`, for `n : ℕ`, has homotopy dimension at most `0` but not at
most `-1`. -/
example (t : (∏ᶜ fun _ : ULift.{1} ℕ ↦ spaces.{0}) _⦋0⦌) (ht : IsFinal _ t) :
    HasHomotopyDimensionLE (∏ᶜ fun _ : ULift.{1} ℕ ↦ spaces.{0}) t 0 ∧
      ¬ HasHomotopyDimensionLE (∏ᶜ fun _ : ULift.{1} ℕ ↦ spaces.{0}) t ⊥ := by
  have hS (_ : ULift.{1} ℕ) := spacesTopos
  have ht' := (isFinal_pi_iff t).1 ht
  rw [IsInfinityTopos.hasHomotopyDimensionLE_pi_iff hS,
    IsInfinityTopos.hasHomotopyDimensionLE_pi_iff hS]
  exact ⟨fun i ↦ hasHomotopyDimensionLE_zero_spaces (ht' i),
    fun h ↦ not_hasHomotopyDimensionLE_bot_spaces (ht' ⟨0⟩) (h ⟨0⟩)⟩

/-- The empty product is an ∞-topos of homotopy dimension at most `-1`. -/
example (X : PEmpty.{2} → SSet.{1}) (t : (∏ᶜ X) _⦋0⦌) :
    IsInfinityTopos.{0, 1} (∏ᶜ X) ∧ HasHomotopyDimensionLE (∏ᶜ X) t ⊥ :=
  ⟨isInfinityTopos_pi fun i ↦ i.elim,
    (IsInfinityTopos.hasHomotopyDimensionLE_pi_iff (fun i ↦ i.elim) t ⊥).2 fun i ↦ i.elim⟩

end HigherToposTheoryExamples.ProductHomotopyDimension
