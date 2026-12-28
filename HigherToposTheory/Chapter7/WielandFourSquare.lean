module

public import HigherToposTheory.Chapter7.WielandFourFlat

/-!
# Iterated Steenrod squares on four faces

Within both instability bounds, the two inner cuts have index `n - i`
and the outer cut has index `n + i - j`.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Expand the composite on arbitrary cochains, before imposing the cocycle condition. -/
theorem squareEvalFun {n i j : ℕ} {m : SimplexCategory} (hi : i ≤ n) (hj : j ≤ n + i)
    (c : Co n m) :
    steenrodSqFun j (n + i) (steenrodSqFun i n c) =
      flat (p := n + i) (q := n + i) (r := n + i - j) (by omega) (n - i) (n - i) c c c c := by
  rw [readFlat _ (by omega) (by omega)]
  simp only [steenrodSqFun, dite_eq_left hi, dite_eq_left hj]

/-- Evaluate the composite of the two simplicial squares on a simplex. -/
theorem squareEval {n : ℕ} {m : SimplexCategory} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n + i)
    (x : (EM n).obj (Opposite.op m)) (β : ⦋n + i + j⦌ ⟶ m) :
    ((steenrodSq j (n + i)).app _ ((steenrodSq i n).app _ x)).1.1 β =
      flat (p := n + i) (q := n + i) (r := n + i - j) (by omega) (n - i) (n - i)
        x.1.1 x.1.1 x.1.1 x.1.1 β :=
  congrFun (squareEvalFun hi hj x.1.1) β

end HigherToposTheory.WielandTower.FourFace
