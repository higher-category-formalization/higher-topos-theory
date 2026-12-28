module

public import HigherToposTheory.Chapter7.WielandSignSwap

/-!
# Reversing the two faces in the signed self-product
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- Reversing the matching convention swaps the two equal-degree factors.
Each face has `n - k` exclusive vertices, so the shuffle changes sign
exactly when this number is odd. -/
theorem signed_reverse {n k N : ℕ} (hN : n + n = N + (k + 1)) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m) :
    (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
      if hEO : (EO.1.card = n + 1 ∧ EO.2.card = n + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
          (∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2),
            decide (if Even (rankBefore (EO.1 ∩ EO.2) x) then x ∈ EO.1 else x ∈ EO.2) = false)
      then faceSign EO.1 EO.2 * (a (faceOfFinset EO.1 hEO.1.1 ≫ β) *
        a (faceOfFinset EO.2 hEO.1.2.1 ≫ β)) else 0) =
    (-1 : ℤ) ^ (n - k) * (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
      if hEO : (EO.1.card = n + 1 ∧ EO.2.card = n + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
          (∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2),
            decide (if Even (rankBefore (EO.1 ∩ EO.2) x) then x ∈ EO.1 else x ∈ EO.2) = true)
      then faceSign EO.1 EO.2 * (a (faceOfFinset EO.1 hEO.1.1 ≫ β) *
        a (faceOfFinset EO.2 hEO.1.2.1 ≫ β)) else 0) := by
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
  rintro ⟨E, O⟩
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E.card = n + 1 ∧ O.card = n + 1 ∧ E ∪ O = Finset.univ
  · have flip (x) (hx : x ∈ Finset.univ \ (E ∩ O)) :
        (decide (if Even (rankBefore (E ∩ O) x) then x ∈ O else x ∈ E) = false) ↔
        (decide (if Even (rankBefore (E ∩ O) x) then x ∈ E else x ∈ O) = true) := by
      have hu : x ∈ E ∪ O := h.2.2.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hu
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hx
      simp only [decide_eq_false_iff_not, decide_eq_true_eq]
      split <;> tauto
    have he := Finset.card_sdiff_add_card E O
    have ho := Finset.card_sdiff_add_card O E
    rw [h.2.2, Finset.card_univ, Fintype.card_fin] at he
    rw [Finset.union_comm, h.2.2, Finset.card_univ, Fintype.card_fin] at ho
    have hs : faceSign O E = (-1 : ℤ) ^ (n - k) * faceSign E O := by
      rw [faceSign_swap, show (E \ O).card = n - k by omega,
        show (O \ E).card = n - k by omega]
      rcases Nat.even_or_odd (n - k) with hp | hp
      · rw [(hp.mul_right _).neg_one_pow, hp.neg_one_pow]
      · rw [(hp.mul hp).neg_one_pow, hp.neg_one_pow]
    simp only [Finset.inter_comm O E, Finset.union_comm O E, h.1, h.2.1, h.2.2,
      and_self, true_and, forall_congr' (fun x => forall_congr' (flip x)), hs]
    split
    · ac_rfl
    · rw [mul_zero]
  · have h' : ¬ (O.card = n + 1 ∧ E.card = n + 1 ∧ O ∪ E = Finset.univ) := by
      rw [Finset.union_comm]
      tauto
    simp [h, h']

end HigherToposTheory.WielandTower
