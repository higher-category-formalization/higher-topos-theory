module

public import HigherToposTheory.Chapter7.WielandUniformPull
import all HigherToposTheory.Chapter7.WielandStageCoordinates
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Testing a fixed geometric differential

Pull the evaluation at the identity back to each pointed input. The resulting
kernel coordinates test nullity without changing the differential.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UniformStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- A single presented differential detects stage compatibility on every pointed source. -/
theorem Presented.tests (M : UnstableModule) (s t : ℕ)
    {q : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t))}
    (h : Presented M s t q) : Tests M s t q := by
  cases h with
  | mk rep _ =>
    intro X x p hp
    obtain ⟨A, read, coords⟩ := Represents.at_input M s t rep x p hp
    -- The lift of these projections is definitionally q.
    exact stage_null_iff M s t x p hp A read (fun j => q ≫ gemProjection _ j)
      (fun j => (coords j).point) (fun j => (coords j).low) (fun j => (coords j).value)

end HigherToposTheory.WielandTower.UniformStage
