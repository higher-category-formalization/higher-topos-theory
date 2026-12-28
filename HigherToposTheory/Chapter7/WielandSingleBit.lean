module

public import HigherToposTheory.Chapter7.WielandPairProfile
public import HigherToposTheory.Chapter7.WielandFaceTest
import HigherToposTheory.Chapter7.WielandMatchingRows
import HigherToposTheory.Chapter7.WielandGapInduction
import HigherToposTheory.Chapter7.WielandPairBasics

/-!
# A single bit detects cocycles one degree above the generator

For HTT Warning 7.2.2.31, a matching of the support of an even profile
reduces evaluation to pairs. The triangle and four-cycle identities then
leave at most the value at the pair of positions zero and two.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

variable {n : ℕ} {F : (Fin (n+2) → ZMod 2) → ZMod 2}

/-- Add a final vertex joined to every vertex in the support of the profile.
The other rows of the matching matrix have support of size zero or two. -/
theorem RowTest.vanish (h : RowTest F) (hz : F (pairProfile 0 2) = 0)
    (v : Fin (n+2) → ZMod 2) : F v = 0 := by
  by_cases hv : ∑ i, v i = 0
  · obtain ⟨G, hs, hd, he, hl, hr⟩ := matching_rows v hv
    have heq := h.boundary G hs hd he
    have hrz (i : Fin (n+2)) : F (deletedRow G i.castSucc) = 0 := by
      rcases hr i with e | ⟨a, ha, e⟩
      · rw [e, h.zero]
      · rw [e]
        exact h.pair_zero hz a (n+1) ha (by omega)
    rw [Fin.sum_univ_castSucc, hl] at heq
    simpa only [hrz, Finset.sum_const_zero, zero_add] using heq
  exact h.odd v hv

/-- For a positive generator, positions zero and two detect the operation. -/
theorem single_bit_injective (n : ℕ) :
    Function.Injective (fun f : EM n ⟶ EM (n+1) => profileEval f (pairProfile 0 2)) := by
  apply profile_test_injective
  intro F ho ha hb hz
  exact RowTest.vanish ⟨ho, ha, hb⟩ hz

end HigherToposTheory.WielandTower
