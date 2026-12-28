module

public import HigherToposTheory.Chapter7.WielandExtractBase
import all HigherToposTheory.Chapter7.WielandPolynomialSquares

/-!
# Binomial coefficients for reflected triangular sums

Reuse the binary Lucas calculation from the polynomial Adem relations.
The forward rows need vanishing away from the diagonal, while the reflected
rows need invariance under a shift above the digits of the lower index.
-/

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

/-- The binary complement of a positive index omits each of its set bits. -/
public theorem complement (k d : ℕ) (hd : 0 < d) (hlt : d < 2 ^ k) :
    ((2 ^ k - 1 - d).choose d : ZMod 2) = 0 :=
  complement_choose hd hlt

/-- Adding a power of two preserves the coefficients below that power. -/
public theorem shift (k d t : ℕ) (hd : d < 2 ^ k) :
    ((2 ^ k + t).choose d : ZMod 2) = t.choose d := by
  induction k generalizing d t with
  | zero =>
    have : d = 0 := by omega
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hd ⊢
    rw [choose_zmod2_lucas, choose_zmod2_lucas t,
      show (2 ^ k * 2 + t) % 2 = t % 2 by omega,
      show (2 ^ k * 2 + t) / 2 = 2 ^ k + t / 2 by omega,
      ih (d / 2) (t / 2) (by omega)]

end HigherToposTheory.WielandTower.Extract
