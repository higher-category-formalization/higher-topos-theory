module

public import HigherToposTheory.Chapter7.WielandRank
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Reindexing the overlap sum for the first Steenrod square -/

public section

namespace HigherToposTheory.WielandTower

open Finset

/-- An overlap of size `n` in an `(n + 1)`-simplex is determined by the two
omitted vertices, listed in increasing order. -/
theorem sum_omitTwo {n : ℕ} (f : Finset (Fin (n + 2)) → ZMod 2)
    (hz : ∀ s, s.card ≠ n → f s = 0) :
    ∑ s, f s = ∑ j, ∑ k with j < k, f (omitTwo j k) := by
  have hc (j k : Fin (n + 2)) : (omitTwo j k)ᶜ = {j, k} := by
    ext i
    simp [omitTwo, or_comm]
  rw [← sum_filter_of_ne (p := fun s => s.card = n)
    (fun s _ h => of_not_not (mt (hz s) h)), sum_sigma']
  symm
  refine sum_bij (fun jk _ => omitTwo jk.1 jk.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro jk hjk
    exact mem_filter.mpr ⟨mem_univ _, omitTwo_card (mem_filter.mp (mem_sigma.mp hjk).2).2⟩
  · rintro ⟨j, k⟩ hjk ⟨a, b⟩ hab he
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hjk hab
    have hp : ({j, k} : Finset _) = {a, b} := by rw [← hc, ← hc, he]
    simp only [Finset.ext_iff, mem_insert, mem_singleton] at hp
    have hj := hp j
    have hk := hp k
    grind
  · intro s hs
    have hcard : (sᶜ).card = 2 := by
      rw [card_compl, Fintype.card_fin, (mem_filter.mp hs).2]
      omega
    obtain ⟨j, k, hjk, he⟩ := card_eq_two.mp hcard
    rcases hjk.lt_or_gt with h | h
    · exact ⟨⟨j, k⟩, by simp [h], compl_injective ((hc j k).trans he.symm)⟩
    · exact ⟨⟨k, j⟩, by simp [h], compl_injective (by rw [hc, he, pair_comm])⟩

end HigherToposTheory.WielandTower
