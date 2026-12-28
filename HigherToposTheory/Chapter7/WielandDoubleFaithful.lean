module

public import HigherToposTheory.Chapter7.WielandDoubleCoefficient
public import HigherToposTheory.Chapter7.WielandLoopCoefficientFaithful

/-!
# Detecting double-loop coefficients on the cyclic nerve

For HTT Warning 7.2.2.31, fixing the entire boundary of the double loop
allows reflection in the outer parameter while retaining the inner loop sides.
-/

public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

/-- Relative homotopy of double loops determines their twice-shifted coefficients. -/
theorem doubleLoopCoordinate_injective (m : ℕ) (a b : {z : ZMod 2 // m - 1 - 1 = 0 → z = 0})
    (h : RelCylinder (relativeSides (loopSides b2))
      (doubleLoopCoordinate m a) (doubleLoopCoordinate m b)) : a = b := by
  cases m with
  | zero => exact Subtype.ext ((a.property rfl).trans (b.property rfl).symm)
  | succ n =>
    exact cyclicLoopCoordinate_injective n a b
      (relCylinder_of_relative_loopCoboundary (loopSides b2) _ _
        ((isLoopAt_iff _ _ _).mp (cyclicLoopCoordinate_loop n a))
        ((isLoopAt_iff _ _ _).mp (cyclicLoopCoordinate_loop n b)) h)

/-- Degree three is the first degree where a nonzero coefficient survives both shifts. -/
theorem doubleLoopCoordinate_three_not_null
    (a : {z : ZMod 2 // 3 - 1 - 1 = 0 → z = 0}) (ha : a.val ≠ 0) :
    ¬ RelCylinder (relativeSides (loopSides b2)) (doubleLoopCoordinate 3 a) (emZero 3) := by
  intro h
  have hz : doubleLoopCoordinate 3 ⟨0, fun _ => rfl⟩ = emZero 3 := by
    rw [doubleLoopCoordinate, cyclicLoopCoordinate_zero, loopCoboundary_emZero]
  rw [← hz] at h
  exact ha (congrArg Subtype.val (doubleLoopCoordinate_injective 3 _ _ h))

end HigherToposTheory.WielandTower
