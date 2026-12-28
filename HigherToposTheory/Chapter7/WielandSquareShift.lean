module

public import HigherToposTheory.Chapter7.WielandEMAdd
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Steenrod squares in coboundary degree

The square of a degree-`n + 1` cocycle has degree `n + 1 + i`. To compare it
with the coboundary of a degree-`n + i` cochain, we put the successor last.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The square on degree-`n + 1` cocycles with target degree `n + i + 1`. -/
def shiftedSq (i n : ℕ) : EM (n + 1) ⟶ EM (n + i + 1) :=
  steenrodSq i (n + 1) ≫ eqToHom (by rw [Nat.add_right_comm n 1 i])

/-- The cup formula in the degree of the coboundary, including the unstable range. -/
def shiftedSqFun (i n : ℕ) {k : SimplexCategory} (b : (⦋n + 1⦌ ⟶ k) → ZMod 2) :
    (⦋n + i + 1⦌ ⟶ k) → ZMod 2 :=
  if h : i ≤ n + 1 then
    cupKFun (p := n + 1) (q := n + 1) (k := n + 1 - i) (N := n + i + 1) (by omega) b b
  else 0

private lemma steenrodSq_cast_app_val (i n N : ℕ) (e : n + i = N)
    {m : SimplexCategoryᵒᵖ} (c : (EM n).obj m) :
    ((steenrodSq i n ≫ eqToHom (congrArg EM e)).app m c).1.1 =
      if h : i ≤ n then
        cupKFun (p := n) (q := n) (k := n - i) (N := N) (by omega) c.1.1 c.1.1
      else 0 := by
  subst N
  rw [eqToHom_refl, Category.comp_id]
  exact steenrodSq_app_val i n c

@[simp]
lemma shiftedSq_app_val (i n : ℕ) {m : SimplexCategoryᵒᵖ} (c : (EM (n + 1)).obj m) :
    ((shiftedSq i n).app m c).1.1 = shiftedSqFun i n c.1.1 :=
  steenrodSq_cast_app_val i (n + 1) (n + i + 1) (Nat.add_right_comm n 1 i) c

end HigherToposTheory.WielandTower
