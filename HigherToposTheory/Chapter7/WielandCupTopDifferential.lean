module

public import HigherToposTheory.Chapter7.WielandSquarePrimitive
public import HigherToposTheory.Chapter7.WielandSquareShift
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The differential of the square primitive at and above the top square

In degree `n + 1` the primitive reduces to the ordinary cup product of a cochain
with its coboundary. Above this degree both operations vanish.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

theorem cobdry_sqPrimitiveFun_top (n : ℕ) {k : SimplexCategory}
    (a : (⦋n⦌ ⟶ k) → ZMod 2) :
    cobdry (sqPrimitiveFun (n + 1) n a) = shiftedSqFun (n + 1) n (cobdry a) := by
  simp only [sqPrimitiveFun, steenrodSqFun, shiftedSqFun, Nat.not_succ_le_self,
    le_refl, ↓reduceDIte, zero_add]
  generalize_proofs h₁ h₂
  revert h₁ h₂
  rw [Nat.sub_self]
  intro _ _
  rw [cobdry_cupKFun_zero, cobdry_cobdry, cupKFun_zero_right, add_zero]

theorem cobdry_sqPrimitiveFun_of_gt (i n : ℕ) (h : n + 1 < i) {k : SimplexCategory}
    (a : (⦋n⦌ ⟶ k) → ZMod 2) :
    cobdry (sqPrimitiveFun i n a) = shiftedSqFun i n (cobdry a) := by
  have hn : n < i := by omega
  simp only [sqPrimitiveFun, steenrodSqFun, shiftedSqFun, not_le.mpr h, not_le.mpr hn,
    ↓reduceDIte, zero_add]
  funext β
  simp [cobdry]

end HigherToposTheory.WielandTower
