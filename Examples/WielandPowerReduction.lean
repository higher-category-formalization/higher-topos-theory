module

import HigherToposTheory.Chapter7.WielandAdemRange
import HigherToposTheory.Chapter7.WielandSmallerAdem

/-!
# The first power of two left by the Adem reduction

The nonpower hypothesis in `ademAt_nonpower` is necessary for raw square
actions. On a line in each degree, let the only nonzero positive squares
be the two arrows of degree two from degree 2 to 4 and from 4 to 6.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

private def twoArrows : SquareAction where
  grade _ := ZMod 2
  sq i n := if i = 0 ∨ i = 2 ∧ (n = 2 ∨ n = 4) then LinearMap.id else 0
  sq_zero := by intros; simp
  unstable := by
    intro i n h y
    rw [ite_eq_right (by omega)]
    rfl

-- Sq¹ vanishes. The only possible nonzero Sq^(b + 1) occurs at b = 1,
-- where its coefficient b - 1 is zero.
private theorem smaller_twoArrows : SmallerAdem twoArrows 2 := by
  intro a b ha _ n x
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact twoArrows.ademAt_zero b n x
  unfold SquareAction.AdemAt
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.mul_zero, Nat.choose_one_right,
    Nat.add_comm 1 b]
  unfold SquareAction.composite
  rw [twoArrows.sq_zero]
  change (0 : twoArrows.grade (n + (b + 1))) = ((b - 1 : ℕ) : ZMod 2) • twoArrows.sq (b + 1) n x
  by_cases h : b = 1
  · subst b
    rw [Nat.sub_self, Nat.cast_zero, zero_smul]
  · have hz : twoArrows.sq (b + 1) n x = 0 := by
      simp [twoArrows, h]
      rfl
    rw [hz, smul_zero]

-- On the degree-two generator, Sq² Sq² gives 1 but Sq³ Sq¹ gives 0.
private theorem power_two_counterexample :
    ∃ M : SquareAction, SmallerAdem M 2 ∧ ∃ x : M.grade 2, ¬ M.AdemAt 2 2 2 x := by
  refine ⟨twoArrows, smaller_twoArrows, (1 : ZMod 2), ?_⟩
  unfold SquareAction.AdemAt
  rw [Fin.sum_univ_two]
  change ¬ (1 : ZMod 2) = (0 : ZMod 2) • (0 : ZMod 2) + (1 : ZMod 2) • (0 : ZMod 2)
  rw [smul_zero, smul_zero, add_zero]
  exact one_ne_zero (α := ZMod 2)

end HigherToposTheory.WielandTower
