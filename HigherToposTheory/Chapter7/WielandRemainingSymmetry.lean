module

public import HigherToposTheory.Chapter7.WielandRemainingShift

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares SimplicialSteenrod SimplicialEilenbergMacLane

/-- The triangular sums for the universal class agree at reflected row indices
in output degree `n + b + a`. -/
theorem universal_symmetry (a b n : ℕ) (ha : 2 ≤ a) (hab : a < 2 * b) (hn : b ≤ n) :
    Extract.Symmetric (Extract.entry (ordinarySquares (EM n)) a b n (emGenerator n)) a b n := by
  intro j hj
  apply tri_shift _ a b (b + (a - 2)) n _ (by omega)
  exact mixComparison_eq (FourOp.Specialize.fullMix (b + (a - 2)) n j
    (2 * n + (n - b) - a - j) (by omega))

end HigherToposTheory.WielandTower
