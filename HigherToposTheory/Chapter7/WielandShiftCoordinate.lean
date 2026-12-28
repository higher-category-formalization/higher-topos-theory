module

public import HigherToposTheory.Chapter7.WielandShiftedPolynomial

/-!
# A shifted coefficient for each free generator

In the Sullivan argument for HTT Warning 7.2.2.31, a generator of degree
`k` needs a value even when the shift `t` leaves no positive monomial.
Truncated subtraction puts all such generators in degree zero, where
pointedness forces the coefficient to vanish.
-/

public noncomputable section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Interpret a pointed scalar as a homogeneous value in the shifted positive tensor. -/
def shiftCoordinate (t k : ℕ) :
    {a : ZMod 2 // k - t = 0 → a = 0} ≃ (positivePolynomialTensor (single t)).grade k :=
  if h : t < k then
    (Equiv.subtypeUnivEquiv (p := fun a : ZMod 2 => k - t = 0 → a = 0)
      (fun _ hz => ((Nat.sub_pos_of_lt h).ne' hz).elim)).trans
      (shiftedPolynomialEquiv t k h).symm.toEquiv
  else
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun a => Subtype.ext (a.property (Nat.sub_eq_zero_of_le (le_of_not_gt h))).symm
      right_inv := fun x => (shiftedPolynomial_trivial t k (le_of_not_gt h)).elim 0 x }

/-- Above the shift, reading the monomial coefficient recovers the given scalar. -/
theorem shiftCoordinate_eval (t k : ℕ) (h : t < k)
    (a : {a : ZMod 2 // k - t = 0 → a = 0}) :
    shiftedPolynomialEquiv t k h (shiftCoordinate t k a) = a.val := by
  rw [shiftCoordinate, dite_eq_left h]
  exact (shiftedPolynomialEquiv t k h).apply_symm_apply a.val

/-- The zero coefficient gives the zero vector in every degree. -/
theorem shiftCoordinate_zero (t k : ℕ) : shiftCoordinate t k ⟨0, by simp⟩ = 0 := by
  by_cases h : t < k
  · apply (shiftedPolynomialEquiv t k h).injective
    rw [shiftCoordinate_eval, map_zero]
  · exact (shiftedPolynomial_trivial t k (le_of_not_gt h)).elim _ _

end HigherToposTheory.WielandTower
