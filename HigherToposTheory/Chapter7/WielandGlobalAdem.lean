module

public import HigherToposTheory.Chapter7.WielandGlobalBoundary
import HigherToposTheory.Chapter7.WielandTriRemaining

/-!
# Universal Adem relations with left index two

The primitive for the two full rows gives symmetry after cancellation of
the mixed terms. Triangular elimination then applies to the universal
class, leaving only powers of two starting at four in the remaining tests.
-/

public section

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis CategoryTheory CategoryTheory.Limits SSet
open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Compare the weighted rows for any two cut indices of the required total degree. -/
theorem fullMix (b n j l : ℕ) (h : j + l + b + 2 = 3 * n) : MixComparison b n j l h :=
  (FourFace.boundary_iff b n j l h).mp (fullBoundary b n j l h)

/-- The universal left-two relation in the range of the remaining tests. -/
theorem universal_two (b n : ℕ) (hb : 2 ≤ b) (hn : b ≤ n) (hd : 3 ≤ n) :
    UniversalAdem 2 b n := by
  apply ademAt_two_of_triSymmetry (ordinarySquares (EM n)) b n (emGenerator n) hb hn
  intro j hj
  exact mixComparison_eq (fullMix b n j (2 * n - 2 + (n - b) - j) (by omega))

/-- The remaining universal tests reduce to left indices four, eight and higher powers. -/
theorem remaining_iff_four :
    RemainingAdem ↔ ∀ k b n : ℕ, 2 ≤ k → 2 ^ k < 2 * b → 2 ≤ b → b ≤ n → 3 ≤ n →
      UniversalAdem (2 ^ k) b n :=
  remainingAdem_iff_four_of_two universal_two

end HigherToposTheory.WielandTower.FourOp.Specialize
