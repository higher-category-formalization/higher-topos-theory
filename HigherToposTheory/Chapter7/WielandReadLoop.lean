module

public import HigherToposTheory.Chapter7.WielandReadFree

/-!
# Reading loop coefficients on homogeneous vectors

For the loop clause of `MatrixAction`, the cochain is read at shift `t + 1`.
Above that shift it determines each output scalar, and in all lower degrees
the loop tuple itself forces the scalar to vanish.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι κ : Type}

/-- Evaluating the vectors on the input loop gives the tuple read from the same cochain. -/
theorem loopValue_eq_of_readsOn (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (v : ∀ j, (freeOn d).grade (e j)) (a : LoopTuple d t)
    (b : (freeOn d).Hom (positivePolynomialTensor (single (t + 1)))) (c : LoopTuple e t)
    (ha : Reads d (t + 1) a b) (hc : ReadsOn d e (t + 1) v c b) :
    (fun j => loopValue d t (e j) (v j) a) = c := by
  funext j
  apply Subtype.ext
  by_cases hj : t + 1 < e j
  · change (opValue d (t + 1) (e j) (v j) (loopShift d t a)).val = (c j).val
    rw [← shiftCoordinate_eval _ _ hj, opValue, Equiv.apply_symm_apply,
      ha.loop_map (e j) (v j), hc j hj]
  · have hz : e j - t - 1 = 0 := by
      rw [Nat.sub_sub]
      exact Nat.sub_eq_zero_of_le (le_of_not_gt hj)
    exact ((loopValue d t (e j) (v j) a).property hz).trans ((c j).property hz).symm

end HigherToposTheory.WielandTower
