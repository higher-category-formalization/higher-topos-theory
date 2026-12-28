module

public import HigherToposTheory.Chapter7.WielandAdemAt
import HigherToposTheory.Chapter7.WielandSignedHalf

/-!
# Applying the first square to an even square

For the reduction to even left indices in the Wieland tower (HTT Warning 7.2.2.31),
only the first-index Adem relations are needed to raise an even square by one.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The sole term of the first-index Adem sum has right factor Sq⁰. -/
theorem first_of_adem {M : SquareAction}
    (h : ∀ i n : ℕ, 0 < i → ∀ x : M.grade n, M.AdemAt 1 i n x)
    {i n : ℕ} (hi : 0 < i) (x : M.grade n) :
    M.sq 1 (n + i) (M.sq i n x) = ((i - 1 : ℕ) : ZMod 2) • M.sq (i + 1) n x := by
  have e := h i n hi x
  unfold SquareAction.AdemAt at e
  rw [Fin.sum_univ_one] at e
  simp only [Fin.val_zero, Nat.sub_zero, Nat.mul_zero, Nat.choose_one_right,
    Nat.add_comm 1 i] at e
  unfold SquareAction.composite at e
  rw [M.sq_zero] at e
  exact e

/-- Applying Sq¹ to a positive even square gives the next odd square. -/
theorem first_even {M : SquareAction}
    (h : ∀ i n : ℕ, 0 < i → ∀ x : M.grade n, M.AdemAt 1 i n x)
    {i n : ℕ} (hi : 0 < i) (he : Even i) (x : M.grade n) :
    M.sq 1 (n + i) (M.sq i n x) = M.sq (i + 1) n x := by
  rw [first_of_adem h hi, ← Nat.choose_one_right (i - 1), firstAdem_coefficient hi,
    ite_eq_left he, one_smul]

end HigherToposTheory.WielandTower
