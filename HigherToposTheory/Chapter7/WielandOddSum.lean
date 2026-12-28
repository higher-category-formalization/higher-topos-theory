module

public import HigherToposTheory.Chapter7.WielandOddCoefficient
public import HigherToposTheory.Chapter7.WielandOddTransport

/-!
# The first square on an even Adem sum

For the universal tests in HTT Warning 7.2.2.31, raising an even left index
by one preserves the summation range. The first square on each composite
supplies the extra factor in the new binomial coefficient.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Applying the first square to the right side of the even relation gives
the right side of the next relation, without assuming the even relation. -/
theorem first_adem_sum {M : SquareAction}
    (h : ∀ i n : ℕ, 0 < i → ∀ x : M.grade n, M.AdemAt 1 i n x)
    {a b n : ℕ} (ha : Even a) (hab : a < 2 * b) (x : M.grade n) :
    M.sq 1 (n + b + a)
      (∑ j : Fin (a / 2 + 1),
        ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) •
          M.composite (a + b - j.val) j.val n (n + b + a) (by omega) x) =
    ∑ j : Fin ((a + 1) / 2 + 1),
      ((b - j.val - 1).choose (a + 1 - 2 * j.val) : ZMod 2) •
        M.composite (a + 1 + b - j.val) j.val n (n + b + (a + 1)) (by omega) x := by
  have half : (a + 1) / 2 = a / 2 := by
    obtain ⟨k, hk⟩ := ha
    omega
  rw [map_sum]
  refine Fintype.sum_equiv (finCongr (congrArg Nat.succ half.symm)) _ _ fun j => ?_
  have hj : 2 * j.val ≤ a := by omega
  have jb : j.val < b := by omega
  rw [map_smul, first_composite h jb, ← mul_smul, ← odd_coefficient ha hj jb]
  rfl

end HigherToposTheory.WielandTower
