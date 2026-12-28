module

public import HigherToposTheory.Chapter7.WielandSignedCup
import HigherToposTheory.Chapter7.WielandCrossings
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

-- The cardinalities select the signedB summand but do not affect the sign comparison.
set_option linter.unusedVariables false in
/-- Removing an overlap vertex from the odd face leaves a matching cut exactly
when the vertex has even rank in the overlap. -/
public theorem sign_inside_b {N n k : ℕ} {I : Finset (Fin (N + 2))} {v : Fin (N + 2)}
    (hv : v ∈ I) (hk : I.card = k + 1) (he : (evenFaceSet I).card = n + 1) :
    let E := evenFaceSet I
    let O := (oddFaceSet I).erase v
    (-1 : ℤ) ^ (n - k) * faceSign (evenFaceSet I) (oddFaceSet I) *
      (-1 : ℤ) ^ rankBefore (oddFaceSet I) v =
    (-1 : ℤ) ^ (n - k) * faceSign E O *
      (if decide (if Even (rankBefore (E ∩ O) v) then v ∈ E else v ∈ O) then 1 else -1) := by
  dsimp only
  have hE := subset_evenFaceSet I hv
  have hO := subset_oddFaceSet I hv
  have hX : v ∉ evenFaceSet I \ oddFaceSet I := fun h ↦ (Finset.mem_sdiff.mp h).2 hO
  have hY : v ∉ oddFaceSet I \ evenFaceSet I := fun h ↦ (Finset.mem_sdiff.mp h).2 hE
  -- The odd rank counts both earlier odd-only vertices and earlier overlap vertices.
  have hr : rankBefore (oddFaceSet I) v =
      rankBefore (oddFaceSet I \ evenFaceSet I) v + rankBefore I v := by
    unfold rankBefore
    rw [← Finset.card_sdiff_add_card_inter _ (evenFaceSet I), Finset.filter_inter,
      Finset.inter_comm (oddFaceSet I), evenFaceSet_inter_oddFaceSet,
      ← Finset.filter_notMem_eq_sdiff, Finset.filter_comm, Finset.filter_notMem_eq_sdiff]
  have hm : (if decide (if Even (rankBefore (evenFaceSet I ∩ (oddFaceSet I).erase v) v)
      then v ∈ evenFaceSet I else v ∈ (oddFaceSet I).erase v) then (1 : ℤ) else -1) =
      (-1 : ℤ) ^ rankBefore I v := by
    rw [Finset.inter_erase, evenFaceSet_inter_oddFaceSet]
    have hr' : rankBefore (I.erase v) v = rankBefore I v := by
      unfold rankBefore
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
    rw [hr']
    rcases Nat.even_or_odd (rankBefore I v) with h | h
    · simp [h, hE, h.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow]
  rw [hm, hr, pow_add]
  unfold faceSign
  rw [Finset.sdiff_erase hE, Finset.erase_sdiff_comm, Finset.erase_eq_of_notMem hY,
    crossings_insert_left hX, pow_add]
  unfold rankBefore
  simp only [mul_assoc]

end HigherToposTheory.WielandTower
