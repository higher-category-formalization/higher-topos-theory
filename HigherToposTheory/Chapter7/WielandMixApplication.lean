module

public import HigherToposTheory.Chapter7.WielandMixCancel
public import HigherToposTheory.Chapter7.WielandMixWeighted
public import HigherToposTheory.Chapter7.WielandTriApplication

/-!
# Weighted cochain comparisons for the left-two tests

The missing geometric input is a primitive for the difference of the
two full rows, including their mixed terms. The corrections remove
both mixed sums, leaving the symmetric rows used in triangular elimination.
-/

@[expose] public section

open CategoryTheory
namespace HigherToposTheory.WielandTower
open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Compare the two orders before projecting onto the diagonal. -/
def MixComparison (b n j l : ℕ) (h : j + l + b + 2 = 3 * n) : Prop :=
  ∃ p : EM n ⟶ cochains (ZMod 2) (n + b + 1),
    ∀ {m : SimplexCategoryᵒᵖ} (x : (EM n).obj m),
      cobdry (p.app m x).1 =
        ((mixRow b n j).app m x).1.1 + ((mixRow b n l).app m x).1.1 +
        ((∑ z : MixIndex j l n, mixIndexWeight z • mixPairValue (mixIndexPair h z) x.1.1) +
         ∑ z : MixIndex l j n, mixIndexWeight z •
           mixPairValue (mixIndexPair (b := b) (by omega) z) x.1.1)

/-- Correct the two mixed sums using the concatenated list of odd terms. -/
theorem mixComparison_eq {b n j l : ℕ} {h : j + l + b + 2 = 3 * n}
    (hc : MixComparison b n j l h) :
    triSum (triEntry (ordinarySquares (EM n)) b n (emGenerator n)) j =
      triSum (triEntry (ordinarySquares (EM n)) b n (emGenerator n)) l := by
  obtain ⟨p, hp⟩ := hc
  have hl : l + j + b + 2 = 3 * n := by omega
  apply mix_cancel b n j l (mixWeighted h ++ mixWeighted hl) p
  intro m x
  rw [List.map_append, List.sum_append, mixWeighted_sum, mixWeighted_sum]
  exact hp x

/-- The weighted comparisons suffice for the universal left-two family.
Constructing their primitives is a separate geometric obligation. -/
theorem remainingAdem_iff_four_of_mixComparison
    (hc : ∀ (b n : ℕ) (_hb : 2 ≤ b) (_hn : b ≤ n) (_hd : 3 ≤ n) (j : ℕ) (_hj : j ≤ n - b),
      MixComparison b n j (2 * n - 2 + (n - b) - j) (by omega)) :
    RemainingAdem ↔ ∀ k b n : ℕ, 2 ≤ k → 2 ^ k < 2 * b → 2 ≤ b → b ≤ n → 3 ≤ n →
      UniversalAdem (2 ^ k) b n := by
  apply remainingAdem_iff_four_of_triSymmetry
  intro b n hb hn hd j hj
  exact mixComparison_eq (hc b n hb hn hd j hj)

end HigherToposTheory.WielandTower
