module

public import HigherToposTheory.Chapter7.WielandConnecting
public import HigherToposTheory.Chapter7.WielandSignedCup
import HigherToposTheory.Chapter7.WielandSignedCrossCup
import HigherToposTheory.Chapter7.WielandSignedHalf
import HigherToposTheory.Chapter7.WielandSignedReduction
import HigherToposTheory.Chapter7.WielandSignedSelf

/-!
# Halving the differential of a signed self cup

The two mixed terms give the coboundary of the next mixed cup. The overlap
term survives reduction modulo two precisely in even square degree.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The halved differential splits into the two mixed cups with Sq¹ and
the parity contribution to the first-index Adem relation. -/
theorem signed_half_cobdry {n k N : ℕ} (h : n + n = N + (k + 1)) (hle : k + 1 ≤ n)
    {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2) (hc : cobdry c = 0)
    (β : ⦋N + 1⦌ ⟶ m) :
    halfBit (cobdry (signedCup h (bitLift c) (bitLift c)) β) =
      cupKFun (p := n + 1) (q := n) (k := k + 1) (N := N + 1) (by omega)
        (steenrodSqFun 1 n c) c β +
      cupKFun (p := n) (q := n + 1) (k := k + 1) (N := N + 1) (by omega)
        c (steenrodSqFun 1 n c) β +
      (if Even (n - (k + 1)) then
        cupKFun (p := n) (q := n) (k := k) (N := N + 1) (by omega) c c β else 0) := by
  rw [signed_self h hle, bitLift_doubled c hc, signedCup_two_left, signedCup_two_right,
    halfBit_signed, sqOne_bit n c hc]
  simp only [signedCup_mod_two, bitLift, Int.cast_natCast, ZMod.natCast_zmod_val]

end HigherToposTheory.WielandTower
