module

public import HigherToposTheory.Chapter7.WielandFourSquare

/-!
# Four-face evaluation of the diagonal representatives

The two index bounds in `mixDiagonal` select the composite. The outer
square vanishes by instability when the third bound in `diagonal` fails.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

private theorem evalComposite {n i j d : ℕ} (hi : i ≤ n) (e : n + i + j = d)
    {m : SimplexCategoryᵒᵖ} (x : (EM n).obj m) :
    (if hj : j ≤ n + i then
      flat (p := n + i) (q := n + i) (r := n + i - j) (N := d) (by omega)
        (n - i) (n - i) x.1.1 x.1.1 x.1.1 x.1.1
    else 0) =
      ((e ▸ (𝟙 (EM n) ≫ steenrodSq i n ≫ steenrodSq j (n + i)) : EM n ⟶ EM d).app m x).1.1 := by
  subst d
  change _ = steenrodSqFun j (n + i) (steenrodSqFun i n x.1.1)
  split_ifs with hj
  · exact (squareEvalFun hi hj _).symm
  · rw [steenrodSqFun, dite_eq_right hj]

/-- Each diagonal term computes the underlying cochain of its representative. -/
theorem diagonal_eq (b n s : ℕ) {m : SimplexCategoryᵒᵖ} (x : (EM n).obj m) :
    diagonal b s x.1.1 = ((mixDiagonal b n s).app m x).1.1 := by
  unfold mixDiagonal
  split_ifs with h
  · have e := evalComposite (i := n - s) (j := b + 2 - (n - s))
      (d := n + b + 2) (by omega) (by omega) x
    rw [Nat.sub_sub_self h.1] at e
    rw [← e, diagonal]
    simp only [h.1, h.2, true_and]
  · rw [diagonal, dite_eq_right (by omega), emZero_app_val]

end HigherToposTheory.WielandTower.FourFace
