module

public import HigherToposTheory.Chapter7.WielandSquarePrimitive
public import HigherToposTheory.Chapter7.WielandSquareShift
import HigherToposTheory.Chapter7.WielandCupSelfDifferential
import HigherToposTheory.Chapter7.WielandCupCrossDifferential
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The differential of the square primitive in the stable range

For `i ≤ n`, the two mixed terms from differentiating the self cup also occur
in the differential of the correction term. They cancel over `ZMod 2`.
-/

@[expose] public section

open CategoryTheory
open HigherToposTheory.SimplicialSteenrod HigherToposTheory.SimplicialEilenbergMacLane
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- The square primitive commutes with the coboundary in the stable range. -/
theorem cobdry_sqPrimitiveFun_le (i n : ℕ) (h : i ≤ n) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ZMod 2) :
    cobdry (sqPrimitiveFun i n a) = shiftedSqFun i n (cobdry a) := by
  have hdeg : n + n = n + i + (n - i) := by omega
  simp only [sqPrimitiveFun, shiftedSqFun, steenrodSqFun, h, show i ≤ n + 1 by omega, ↓reduceDIte]
  -- Generalize the degree equalities so that both dependent cup indices rewrite together.
  generalize_proofs hcross hshift
  revert hcross hshift
  rw [show n + 1 - i = n - i + 1 by omega]
  intro hcross hshift
  rw [cobdry_add, cobdry_cup_self hdeg, cobdry_cup_cross hdeg]
  funext β
  simp only [Pi.add_apply]
  have cancel (x y z : ZMod 2) : x + y + (z + y + x) = z := by
    calc
      _ = x + x + (y + y) + z := by ac_rfl
      _ = z := by simp
  exact cancel _ _ _

end HigherToposTheory.WielandTower
