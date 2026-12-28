module

public import HigherToposTheory.Chapter7.WielandActualData

/-!
# Relation tests for the same corrected family

For HTT Warning 7.2.2.31, the upper representatives determine the individual
range test, while simultaneous realization requires a lift on the free cover.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ActualRange

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule)

local notation "v" => fiberPoint f x y hf
local notation "B" => shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)

/-- Every relation has a base preimage, including at the cutoff. A simultaneous
lift for this same family is equivalent to solving the correction problem. -/
theorem relations (p : ∀ k, M.grade k → (Y ⟶ EM (k - (t + 1) + 1))) (L : M.Hom C)
    (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k)
    (h : Inputs f x y t M p L) (hc : Corrects f x y hf t M p V) :
    InRange f x y hf t M V ∧ (Solves f x y hf t M p ↔ Lifts f x y hf t M V) := by
  obtain ⟨hp, hread⟩ := h
  constructor
  · apply corrected_relations_in_range f x y hf t M (pointedSquares_adem y)
      (pointedSquares_adem v) (pointedSquares_adem x) L V
    intro k a e
    obtain ⟨c, hcorr, heq⟩ := hc k a e
    exact ⟨p k a, c, hp k a, hcorr, (hread k a e).2, heq⟩
  · exact corrected_family_iff_extension f x y hf (t + 1) (pointedSquares_adem v)
      (pointedSquares_adem x) M V p hp hc

end HigherToposTheory.WielandTower.ActualRange
