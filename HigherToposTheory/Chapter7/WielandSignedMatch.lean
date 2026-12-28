module

public import HigherToposTheory.Chapter7.WielandSignedCup
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Matching faces in the signed cup differential

Adapted from the first reindexing in `cobdry_cupKFun_succ` in
`SimplicialSteenrodSquares`, based on windshower's Wieland calculations.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- A matching pair of faces is determined by its overlap. Reindexing by that
overlap preserves the shuffle sign and both cochain evaluations. -/
theorem signed_match {n k N : ℕ} (hN : n + n = N + (k + 1)) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m) :
    (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
      if hEO : (EO.1.card = n + 1 ∧ EO.2.card = n + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
          (∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2),
            decide (if Even (rankBefore (EO.1 ∩ EO.2) x) then x ∈ EO.1 else x ∈ EO.2) = true) then
        faceSign EO.1 EO.2 * (a (faceOfFinset EO.1 hEO.1.1 ≫ β) *
          a (faceOfFinset EO.2 hEO.1.2.1 ≫ β))
      else 0) = signedCup (p := n) (q := n) (k := k) (N := N + 1) (by omega) a a β := by
  unfold signedCup
  let pairs := Finset.univ.filter (fun EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)) ↦
    (EO.1.card = n + 1 ∧ EO.2.card = n + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
    ∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2), isEvenMatch EO.1 EO.2 x = true)
  let overlaps := Finset.univ.filter (fun I : Finset (Fin (N + 2)) ↦
    I.card = k + 1 ∧ (evenFaceSet I).card = n + 1)
  rw [← Finset.sum_subset (Finset.subset_univ pairs) (fun EO _ h ↦ by
        exact dite_eq_right (fun hc ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))),
      ← Finset.sum_subset (Finset.subset_univ overlaps) (fun I _ h ↦ by
        exact dite_eq_right (fun hc ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))]
  have maps : ∀ I ∈ overlaps, (evenFaceSet I, oddFaceSet I) ∈ pairs := by
    intro I hi
    have h := (Finset.mem_filter.mp hi).2
    have ho := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := N + 1)
      (by omega) h.1 h.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h.2, ho, evenFaceSet_union_oddFaceSet I⟩,
      fun x _ ↦ ?_⟩
    unfold isEvenMatch
    rw [evenFaceSet_inter_oddFaceSet]
    rcases Nat.even_or_odd (rankBefore I x) with he | ho'
    · simp [he, mem_evenFaceSet]
    · simp [Nat.not_even_iff_odd.2 ho', mem_oddFaceSet, ho']
  symm
  refine Finset.sum_bij (fun I _ ↦ (evenFaceSet I, oddFaceSet I)) maps ?_ ?_ ?_
  · intro I _ J _ h
    simpa only [evenFaceSet_inter_oddFaceSet] using congrArg (fun z ↦ z.1 ∩ z.2) h
  · rintro ⟨E, O⟩ hEO
    have ⟨hC, hT⟩ := (Finset.mem_filter.1 hEO).2
    let B := E ∩ O
    have hBcard : B.card = k + 1 := by
      change (E ∩ O).card = k + 1
      have h1 := Finset.card_union_add_card_inter E O
      rw [hC.2.2, Finset.card_univ, Fintype.card_fin, hC.1, hC.2.1] at h1
      omega
    have hEeq : evenFaceSet B = E := by
      ext x
      by_cases hxB : x ∈ B
      · simp [mem_evenFaceSet, hxB, (Finset.mem_inter.1 hxB).1]
      · have hx := hT x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxB⟩)
        unfold isEvenMatch at hx
        rcases Nat.even_or_odd (rankBefore B x) with hEv | hOd
        · simp only [B, hEv, ↓reduceIte, decide_eq_true_eq] at hx
          simp [mem_evenFaceSet, hEv, hx]
        · have hNotEv := Nat.not_even_iff_odd.2 hOd
          simp only [B, hNotEv, ↓reduceIte, decide_eq_true_eq] at hx
          have hxNotE : x ∉ E := fun hxE ↦ hxB (Finset.mem_inter.2 ⟨hxE, hx⟩)
          simp [mem_evenFaceSet, hxB, hNotEv, hxNotE]
    have hOeq : oddFaceSet B = O := by
      ext x
      by_cases hxB : x ∈ B
      · simp [mem_oddFaceSet, hxB, (Finset.mem_inter.1 hxB).2]
      · have h1 : x ∈ oddFaceSet B ↔ x ∉ evenFaceSet B := by
          simp only [mem_oddFaceSet, mem_evenFaceSet, hxB, false_or, Nat.not_even_iff_odd]
        have h2 : x ∈ O ↔ x ∉ E := by
          have hu : x ∈ E ∪ O := by rw [hC.2.2]; exact Finset.mem_univ x
          rw [Finset.mem_union] at hu
          exact ⟨fun hxO hxE ↦ hxB (Finset.mem_inter.2 ⟨hxE, hxO⟩), hu.resolve_left⟩
        rw [h1, hEeq, h2]
    exact ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hBcard, hEeq.symm ▸ hC.1⟩,
      Prod.ext hEeq hOeq⟩
  · intro I hi
    rw [dite_eq_left (Finset.mem_filter.mp hi).2]
    have hm := (Finset.mem_filter.mp (maps I hi)).2
    unfold isEvenMatch at hm
    rw [dite_eq_left hm]

end HigherToposTheory.WielandTower
