module

public import HigherToposTheory.Chapter7.WielandOddFirst

/-!
# Applying the first square to an Adem summand

For the Sullivan argument in HTT Warning 7.2.2.31, the two composites
are transported to the common output degrees of consecutive Adem sums.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Applying Sq¹ raises the outer index and contributes its predecessor modulo two. -/
theorem first_composite {M : SquareAction}
    (h : ∀ i n : ℕ, 0 < i → ∀ x : M.grade n, M.AdemAt 1 i n x)
    {a b j n : ℕ} (hj : j < b) (x : M.grade n) :
    M.sq 1 (n + b + a) (M.composite (a + b - j) j n (n + b + a) (by omega) x) =
      ((a + b - j - 1 : ℕ) : ZMod 2) •
        M.composite (a + 1 + b - j) j n (n + b + (a + 1)) (by omega) x := by
  have step (i d : ℕ) (hi : 0 < i) (hd : n + j + i = d) :
      M.sq 1 d (M.composite i j n d hd x) =
        ((i - 1 : ℕ) : ZMod 2) • M.composite (i + 1) j n (d + 1) (by omega) x := by
    subst d
    exact first_of_adem h hi (M.sq j n x)
  simp only [show a + 1 + b - j = a + b - j + 1 by omega]
  exact step (a + b - j) (n + b + a) (by omega) (by omega)

end HigherToposTheory.WielandTower
