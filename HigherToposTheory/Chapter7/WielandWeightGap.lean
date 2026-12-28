module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Recovering gaps from cuts

Extracted from the inverse calculation in `CyclicNerveSquares`, adapted there from
windshower's `ClassifyingSteenrodAction.lean`. Only the total gap length is needed.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

private theorem gap_finset {p i : ℕ} (g : Gaps i) (hs : ∑ r, g r = p-i) (hi : i ≤ p)
    (hc : (finsetOfGap g hs hi).card = i+1) : gapOfFinset (finsetOfGap g hs hi) hc = g := by
  let partialSum (j : ℕ) := ∑ r ∈ Finset.univ.filter (fun r : Fin (i+2) ↦ r.val ≤ j), g r
  have cut (j : Fin (i+1)) :
      ((finsetOfGap g hs hi).orderEmbOfFin hc j).val = j.val + partialSum j.val := by
    let pos : Fin (i+1) → Fin (p+1) := fun k ↦ ⟨k.val + partialSum k.val, by
      have hle : partialSum k.val ≤ ∑ r, g r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega⟩
    have hEmb : OrderEmbedding.ofStrictMono pos (finsetOfGap_orderEmb g hs hi).1 =
        (finsetOfGap g hs hi).orderEmbOfFin hc := by
      refine Finset.orderEmbOfFin_unique' hc fun k ↦ ?_
      exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
    rw [← hEmb]
    rfl
  funext r
  unfold gapOfFinset
  by_cases h0 : r.val = 0
  · rw [dite_eq_left h0, cut]
    have first : Finset.univ.filter (fun s : Fin (i+2) ↦ s.val ≤ 0) = {r} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    change 0 + partialSum 0 = g r
    unfold partialSum
    rw [first, Finset.sum_singleton, zero_add]
  rw [dite_eq_right h0]
  have step : partialSum r.val = g r + partialSum (r.val - 1) := by
    have split : Finset.univ.filter (fun s : Fin (i+2) ↦ s.val ≤ r.val) =
        insert r (Finset.univ.filter (fun s : Fin (i+2) ↦ s.val ≤ r.val - 1)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    unfold partialSum
    rw [split, Finset.sum_insert (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega)]
  by_cases hl : r.val = i+1
  · rw [dite_eq_left hl, cut]
    have last : partialSum r.val = p-i := by
      unfold partialSum
      rw [Finset.filter_true_of_mem (by intros; omega), hs]
    rw [show r.val - 1 = i by omega] at step
    change p - (i + partialSum i) = g r
    omega
  · rw [dite_eq_right hl, cut, cut]
    change r.val + partialSum r.val - (r.val - 1 + partialSum (r.val - 1)) - 1 = g r
    omega

end HigherToposTheory.WielandTower.ShuffleWeight
