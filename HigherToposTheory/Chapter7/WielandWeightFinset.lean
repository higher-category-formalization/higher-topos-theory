module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

/-- Recover the cuts by adding each index to the total length of the preceding gaps.
Adapted from windshower's partial sum argument in `CyclicNerveSquares.gapOfFinset_sum`. -/
private theorem finset_gap {p i : ℕ} (I : Finset (Fin (p+1))) (h : I.card = i+1)
    (hi : i ≤ p) : finsetOfGap (gapOfFinset I h) (gapOfFinset_sum I h) hi = I := by
  refine Eq.trans ?_ (Finset.image_orderEmbOfFin_univ I h)
  unfold finsetOfGap
  refine Finset.image_congr fun ⟨j, hj⟩ hjmem ↦ Fin.ext ?_
  clear hjmem
  change j + ∑ r ∈ Finset.univ.filter (fun r : Fin (i+2) ↦ r.val ≤ j), gapOfFinset I h r =
    (I.orderEmbOfFin h ⟨j, hj⟩).val
  induction j with
  | zero =>
    have hzero : Finset.univ.filter (fun r : Fin (i+2) ↦ r.val ≤ 0) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero, Nat.le_zero]
    rw [hzero, Finset.sum_singleton, Nat.zero_add]
    simp [gapOfFinset]
  | succ j ih =>
    let r : Fin (i+2) := ⟨j+1, by omega⟩
    have hsplit : Finset.univ.filter (fun k : Fin (i+2) ↦ k.val ≤ j+1) =
        insert r (Finset.univ.filter (fun k : Fin (i+2) ↦ k.val ≤ j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r]
      omega
    rw [hsplit, Finset.sum_insert (by simp [r])]
    have hgap : gapOfFinset I h r =
        (I.orderEmbOfFin h ⟨j+1, hj⟩).val - (I.orderEmbOfFin h ⟨j, by omega⟩).val - 1 := by
      simp [gapOfFinset, r, show j ≠ i by omega]
    rw [hgap]
    have hlt : (I.orderEmbOfFin h ⟨j, by omega⟩).val < (I.orderEmbOfFin h ⟨j+1, hj⟩).val :=
      (I.orderEmbOfFin h).strictMono (Nat.lt_succ_self j)
    have hprev := ih (by omega)
    omega
