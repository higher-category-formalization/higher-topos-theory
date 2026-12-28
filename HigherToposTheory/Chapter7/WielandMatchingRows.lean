module

public import HigherToposTheory.Chapter7.WielandPairProfile
import HigherToposTheory.Chapter7.WielandDeletedSum
import HigherToposTheory.Chapter7.WielandEvenMatching
import HigherToposTheory.Chapter7.WielandMatchingMatrix
import HigherToposTheory.Chapter7.WielandPairBasics
import HigherToposTheory.Chapter7.WielandPairDelete
import HigherToposTheory.Chapter7.WielandSupportParity

/-!
# Realizing an even profile as a deleted row

For HTT Warning 7.2.2.31, match the support of an even profile and join
each matched vertex to one extra vertex. Deleting the diagonal leaves
the prescribed profile at the extra vertex and only zeros or pairs elsewhere.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Realize an even profile in a matrix for the boundary equation of a row test.
Every nonzero pair in the other deleted rows ends at the last position. -/
theorem matching_rows {n : ℕ} (v : Fin (n + 2) → ZMod 2) (hv : ∑ i, v i = 0) :
    ∃ G : Fin (n + 3) → Fin (n + 3) → ZMod 2,
      (∀ i j, G i j = G j i) ∧ (∀ i, G i i = 0) ∧ (∀ i, ∑ j, G i j = 0) ∧
      deletedRow G (Fin.last (n + 2)) = v ∧
      ∀ i : Fin (n + 2), deletedRow G i.castSucc = 0 ∨
        ∃ a : ℕ, a < n + 1 ∧ deletedRow G i.castSucc = pairProfile a (n + 1) := by
  obtain ⟨p, hp, hs⟩ := even_matching _ (support_even v hv)
  have hm (i : Fin (n + 2)) : p i ≠ i ↔ v i ≠ 0 := by
    simpa using hs i
  obtain ⟨G, hsym, hd, hl, hr⟩ := matching_matrix v p hp hm
  have rows (i : Fin (n + 2)) : deletedRow G i.castSucc = 0 ∨
      ∃ a : ℕ, a < n + 1 ∧ deletedRow G i.castSucc = pairProfile a (n + 1) := by
    unfold deletedRow
    rw [hr i]
    by_cases hi : v i = 0
    · rw [ite_eq_left hi]
      exact Or.inl rfl
    rw [ite_eq_right hi]
    have hne : (p i).val ≠ i.val := fun e => (hm i).2 hi (Fin.ext e)
    refine Or.inr ⟨if (p i).val < i.val then (p i).val else (p i).val - 1,
      by split <;> omega, ?_⟩
    have hlast : n + 2 ≠ i.castSucc.val := (ne_of_lt i.isLt).symm
    rw [deleted_pair i.castSucc hne hlast, Fin.val_castSucc,
      ite_eq_right (not_lt.mpr i.isLt.le), show n + 2 - 1 = n + 1 by omega]
  refine ⟨G, hsym, hd, ?_, hl, rows⟩
  intro i
  apply (deletedRow_sum_iff G hd i).mp
  cases i using Fin.lastCases with
  | last => rw [hl, hv]
  | cast j =>
    rcases rows j with h | ⟨a, ha, h⟩
    · simp [h]
    rw [h]
    exact pairProfile_sum (by omega) (by omega) (ne_of_lt ha)

end HigherToposTheory.WielandTower
