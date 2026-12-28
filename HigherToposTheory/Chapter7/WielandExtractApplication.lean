module

public import HigherToposTheory.Chapter7.WielandExtractFormula
public import HigherToposTheory.Chapter7.WielandExtractAction
public import HigherToposTheory.Chapter7.WielandExtractSupport

/-!
# From reflected binomial sums to the pointwise Adem relation

Only symmetry needs to be supplied for a given class. The two support
conditions follow from the cup index convention and instability.
-/

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

/-- Extract the relation at any inadmissible pair with inner index at most
the degree of the input. -/
theorem adem_of_symmetry (M : SquareAction) (a b n : ℕ) (x : M.grade n)
    (hb : b ≤ n) (ha : a < 2*b) (hs : Symmetric (entry M a b n x) a b n) :
    M.AdemAt a b n x :=
  (entry_iff M a b n x hb ha).mpr
    (formula _ a b n hb ha (above M a b n x) (unstable M a b n x) hs)

end HigherToposTheory.WielandTower.Extract
