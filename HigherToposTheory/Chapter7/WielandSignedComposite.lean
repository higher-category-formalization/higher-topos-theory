module

public import HigherToposTheory.Chapter7.WielandSignedCorrection
import HigherToposTheory.Chapter7.WielandSignedCrossCup
import HigherToposTheory.Chapter7.WielandSignedConnecting
import HigherToposTheory.Chapter7.WielandSignedHalving
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The first square of a square below the top degree

The two mixed terms in the halved integral differential form the
coboundary of the mixed part of the correction cochain.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A cochain witness for the first-index relation at positive overlap. -/
theorem signed_composite {n k N : ℕ} (h : n + n = N + (k + 1)) (hle : k + 1 ≤ n)
    {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2) (hc : cobdry c = 0) :
    steenrodSqFun 1 N (cupKFun h c c) = cobdry (signedCorrection h c) +
      (if Even (n - (k + 1)) then
        cupKFun (p := n) (q := n) (k := k) (N := N + 1) (by omega) c c else 0) := by
  rw [signed_connecting h hle c hc, signedCorrection, cobdry_add, cobdry_mixed_half h c hc]
  funext β
  simp only [Pi.add_apply, signed_half_cobdry h hle c hc β, ite_apply, Pi.zero_apply]
  ac_rfl

end HigherToposTheory.WielandTower
