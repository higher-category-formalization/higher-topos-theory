module

public import HigherToposTheory.Chapter7.WielandCrossings
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-! # Boundary sign for deleting an overlap vertex from the even face -/

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- Deleting an overlap vertex from the even face gives the positive cut sign
exactly when the vertex matches the odd face at its new overlap rank. -/
public theorem sign_inside_a {N n k : ℕ} {I : Finset (Fin (N + 2))} {v : Fin (N + 2)}
    (hv : v ∈ I) (hk : I.card = k + 1) (he : (evenFaceSet I).card = n + 2) (hle : k ≤ n) :
    let E := (evenFaceSet I).erase v
    let O := oddFaceSet I
    faceSign (evenFaceSet I) (oddFaceSet I) * (-1 : ℤ) ^ rankBefore (evenFaceSet I) v =
      (-1 : ℤ) ^ (n - k) * faceSign E O *
        (if decide (if Even (rankBefore (E ∩ O) v) then v ∈ E else v ∈ O) then 1 else -1) := by
  dsimp only
  have hvE := subset_evenFaceSet I hv
  have hvO := subset_oddFaceSet I hv
  let X := evenFaceSet I \ oddFaceSet I
  let Y := oddFaceSet I \ evenFaceSet I
  have hx : v ∉ X := fun h => (Finset.mem_sdiff.mp h).2 hvO
  have hy : v ∉ Y := fun h => (Finset.mem_sdiff.mp h).2 hvE
  -- Only the even-exclusive vertices after v contribute new crossings.
  have hsign : faceSign ((evenFaceSet I).erase v) (oddFaceSet I) =
      (-1 : ℤ) ^ (crossings X Y + (X.filter (v < ·)).card) := by
    unfold faceSign
    rw [Finset.erase_sdiff_comm, Finset.erase_eq_of_notMem hx, Finset.sdiff_erase hvO,
      crossings_insert_right hy]
  have hcount : (X.filter (v < ·)).card + rankBefore (evenFaceSet I) v =
      n - k + 1 + rankBefore I v := by
    have hcard := Finset.card_sdiff_add_card_inter (evenFaceSet I) (oddFaceSet I)
    rw [evenFaceSet_inter_oddFaceSet, hk, he] at hcard
    have hr := Finset.card_sdiff_add_card_inter ((evenFaceSet I).filter (· < v)) (oddFaceSet I)
    have hb : (evenFaceSet I).filter (· < v) \ oddFaceSet I = X.filter (· < v) := by
      ext x
      simp only [X, Finset.mem_sdiff, Finset.mem_filter, and_right_comm]
    rw [hb, Finset.filter_inter, evenFaceSet_inter_oddFaceSet] at hr
    have hsplit := Finset.card_filter_add_card_filter_not (s := X) (· < v)
    have ha : X.filter (fun x => ¬ x < v) = X.filter (v < ·) := by
      apply Finset.filter_congr
      intro x h
      exact ⟨fun hn => lt_of_le_of_ne (le_of_not_gt hn) (fun e => hx (e.symm ▸ h)),
        fun hl => not_lt_of_ge hl.le⟩
    rw [ha] at hsplit
    change X.card + _ = _ at hcard
    change (X.filter (· < v)).card + rankBefore I v = rankBefore (evenFaceSet I) v at hr
    rw [← hr, ← Nat.add_assoc, Nat.add_comm _ (X.filter (· < v)).card, hsplit]
    omega
  have hrank : rankBefore ((evenFaceSet I).erase v ∩ oddFaceSet I) v = rankBefore I v := by
    rw [Finset.erase_inter, evenFaceSet_inter_oddFaceSet, rankBefore, Finset.filter_erase,
      Finset.erase_eq_of_notMem (by simp)]
    rfl
  rw [hsign, hrank]
  have hmatch : (if decide (if Even (rankBefore I v) then v ∈ (evenFaceSet I).erase v
      else v ∈ oddFaceSet I) then (1 : ℤ) else -1) = (-1 : ℤ) ^ (rankBefore I v + 1) := by
    rw [pow_succ]
    rcases Nat.even_or_odd (rankBefore I v) with h | h
    · simp [h, h.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr h, hvO, h.neg_one_pow]
  rw [hmatch]
  change (-1 : ℤ) ^ crossings X Y * _ = _
  rw [← pow_add, ← pow_add, ← pow_add]
  generalize (X.filter (v < ·)).card = t at *
  rw [show n - k + (crossings X Y + t) + (rankBefore I v + 1) =
      crossings X Y + rankBefore (evenFaceSet I) v + 2 * t by omega,
    pow_add _ _ (2 * t), pow_mul]
  simp

end HigherToposTheory.WielandTower
