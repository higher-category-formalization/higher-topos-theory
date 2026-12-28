module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-! # Coboundary of the cross term in the cochain primitive for Steenrod squares -/

@[expose] public section

open CategoryTheory
open scoped Simplicial
open HigherToposTheory.SimplicialSteenrod HigherToposTheory.SimplicialEilenbergMacLane

namespace HigherToposTheory.WielandTower

/-- The cross term contributes the square of the coboundary and the two mixed terms
that cancel against the coboundary of the self product. -/
theorem cobdry_cup_cross {n k N : ℕ} (h : n + n = N + k) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ZMod 2) :
    cobdry (cupKFun (p := n) (q := n + 1) (k := k + 1) (N := N) (by omega) a (cobdry a)) =
      cupKFun (p := n + 1) (q := n + 1) (k := k + 1) (N := N + 1) (by omega)
        (cobdry a) (cobdry a) +
      cupKFun (p := n) (q := n + 1) (k := k) (N := N + 1) (by omega) a (cobdry a) +
      cupKFun (p := n + 1) (q := n) (k := k) (N := N + 1) (by omega) (cobdry a) a := by
  rw [cobdry_cupKFun_succ, cobdry_cobdry, cupKFun_zero_right, add_zero]

end HigherToposTheory.WielandTower
