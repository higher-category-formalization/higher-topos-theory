module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

@[expose] public section

noncomputable section

open CategoryTheory
open HigherToposTheory.SimplicialEilenbergMacLane HigherToposTheory.SimplicialSteenrod
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- The cochain primitive for the shifted square. The correction term uses cup-zero
when `i = n + 1`, one degree beyond the top square of `a`. -/
def sqPrimitiveFun (i n : ℕ) {k : SimplexCategory} (a : (⦋n⦌ ⟶ k) → ZMod 2) :
    (⦋n + i⦌ ⟶ k) → ZMod 2 :=
  steenrodSqFun i n a +
    if h : i ≤ n + 1 then
      cupKFun (p := n) (q := n + 1) (k := n + 1 - i) (N := n + i) (by omega) a (cobdry a)
    else 0

/-- On cocycles the primitive agrees with the ordinary square. -/
theorem sqPrimitiveFun_closed (i n : ℕ) {k : SimplexCategory} (a : (⦋n⦌ ⟶ k) → ZMod 2)
    (ha : cobdry a = 0) : sqPrimitiveFun i n a = steenrodSqFun i n a := by
  unfold sqPrimitiveFun
  split
  · rw [ha, cupKFun_zero_right, add_zero]
  · exact add_zero _

/-- The primitive preserves the zero cochain in every degree. -/
@[simp]
theorem sqPrimitiveFun_zero (i n : ℕ) {k : SimplexCategory} :
    sqPrimitiveFun i n (k := k) 0 = 0 := by
  unfold sqPrimitiveFun steenrodSqFun
  split_ifs <;> simp only [cupKFun_zero_left, add_zero]

end HigherToposTheory.WielandTower
