module

public import HigherToposTheory.Chapter7.WielandConnecting
import all HigherToposTheory.Chapter7.WielandConnecting
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Mixed terms in the first-square Adem relation

The integral coboundary of the bit lift contributes twice the connecting
cochain. After reduction modulo two, the two orders of the mixed product
with the first square sum to a coboundary.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Division by two in the connecting cochain is exact on cocycles. -/
theorem bitLift_doubled {n : ℕ} {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2)
    (hc : cobdry c = 0) :
    cobdry (bitLift c) = fun x => 2 * halfLift c x := by
  funext x
  have hd : (2 : ℤ) ∣ cobdry (bitLift c) x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (bitLift_even c hc x)
  exact (Int.mul_ediv_cancel' hd).symm

/-- The next cup product witnesses cancellation of the two mixed terms. -/
theorem cobdry_mixed_half {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}
    (c : (⦋n⦌ ⟶ m) → ZMod 2) (hc : cobdry c = 0) :
    cobdry (cupKFun (p := n) (q := n + 1) (k := k + 1) (N := N) (by omega)
      c (steenrodSqFun 1 n c)) =
    cupKFun (p := n + 1) (q := n) (k := k) (N := N + 1) (by omega) (steenrodSqFun 1 n c) c +
    cupKFun (p := n) (q := n + 1) (k := k) (N := N + 1) (by omega) c (steenrodSqFun 1 n c) := by
  rw [cobdry_cupKFun_succ, hc, cobdry_steenrodSqFun_eq_zero 1 n hc,
    cupKFun_zero_left, cupKFun_zero_right, zero_add, zero_add]
  exact add_comm _ _

end HigherToposTheory.WielandTower
