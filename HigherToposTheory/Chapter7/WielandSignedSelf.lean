module

public import HigherToposTheory.Chapter7.WielandSignedCup
import HigherToposTheory.Chapter7.WielandSignedBalance
import HigherToposTheory.Chapter7.WielandSignedInterior
import HigherToposTheory.Chapter7.WielandSignedMatch
import HigherToposTheory.Chapter7.WielandSignedReverse

/-!
# Integral differential of a signed self cup

The matching and reversed pairs of faces contribute opposite boundary
orientations. Reversing the shuffle gives the remaining parity sign.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The overlap contributes twice the next cup precisely in even square degree. -/
theorem signed_self {n k N : ℕ} (hN : n+n = N+(k+1)) (hle : k+1 ≤ n)
    {m : SimplexCategory} (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N+1⦌ ⟶ m) :
    cobdry (signedCup hN a a) β =
      signedCup (p := n+1) (q := n) (k := k+1) (N := N+1) (by omega) (cobdry a) a β +
      (-1 : ℤ) ^ (n-(k+1)) *
        signedCup (p := n) (q := n+1) (k := k+1) (N := N+1) (by omega) a (cobdry a) β -
      (if Even (n-(k+1)) then 2 else 0) *
        signedCup (p := n) (q := n) (k := k) (N := N+1) (by omega) a a β := by
  rw [signed_balance, signed_interior hN hle a β, signed_reverse hN a β, signed_match hN a β,
    ← self_sign_factor hle]
  simp only [mul_assoc, sub_mul, one_mul]

end HigherToposTheory.WielandTower
