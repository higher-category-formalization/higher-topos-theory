module

public import HigherToposTheory.Chapter7.WielandTriSum
public import HigherToposTheory.Chapter7.WielandTwoRemaining
import HigherToposTheory.Chapter7.WielandTriAction
import HigherToposTheory.Chapter7.WielandTriExtract
import HigherToposTheory.Chapter7.WielandTriRemaining
import HigherToposTheory.Chapter7.WielandTriShort
import HigherToposTheory.Chapter7.WielandTriVanish

/-!
# From symmetric binomial sums to universal Adem tests

Symmetry is a hypothesis on the nested operations. Its geometric
construction and the remaining powers of two are separate obligations.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares SimplicialEilenbergMacLane

/-- Symmetry for one input implies its left-two relation. -/
theorem ademAt_two_of_triSymmetry (M : SquareAction) (b n : ℕ) (x : M.grade n)
    (hb : 2 ≤ b) (hn : b ≤ n) (hs : TriSymmetry (triEntry M b n x) n (n - b)) :
    M.AdemAt 2 b n x := by
  apply (triEntry_iff M b n x hb hn).mpr
  have ht := triEntry_above M b n x
  by_cases short : n - b < 2
  · have hz := triEntry_top_zero M b n x (by omega)
    rw [hz, smul_zero, add_zero]
    exact tri_short _ n (n - b) (by omega) short ht hs hz
  obtain ⟨r, hr⟩ : ∃ r, n - b = r + 2 := ⟨n - b - 2, by omega⟩
  rw [hr] at hs ⊢
  exact tri_extract _ b n r hb (by omega) ht hs

/-- With the universal binomial comparisons, the remaining tests
start at the fourth square and input degree three. -/
theorem remainingAdem_iff_four_of_triSymmetry
    (hs : ∀ b n : ℕ, 2 ≤ b → b ≤ n → 3 ≤ n →
      TriSymmetry (triEntry (ordinarySquares (EM n)) b n (emGenerator n)) n (n - b)) :
    RemainingAdem ↔ ∀ k b n : ℕ, 2 ≤ k → 2 ^ k < 2 * b → 2 ≤ b → b ≤ n → 3 ≤ n →
      UniversalAdem (2 ^ k) b n := by
  apply remainingAdem_iff_four_of_two
  intro b n hb hn h
  exact ademAt_two_of_triSymmetry _ b n _ hb hn (hs b n hb hn h)

end HigherToposTheory.WielandTower
