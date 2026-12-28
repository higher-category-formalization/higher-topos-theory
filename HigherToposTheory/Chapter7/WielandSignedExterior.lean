module

public import HigherToposTheory.Chapter7.WielandSignedCup
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import Mathlib.Algebra.BigOperators.Ring.Finset

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

/-!
# Exterior terms of the signed overlap differential

Adapted from the reindexing in `SimplicialSteenrodSquares.cobdry_cupKFun_unified`,
originally from windshower's exploratory Wieland calculations. Each omitted
vertex belongs to exactly one of the two faces outside the overlap.
-/

private theorem exterior_aux
    (sign_outside_a : ∀ {N : ℕ} {I : Finset (Fin (N + 2))} {v : Fin (N + 2)},
      v ∉ I → v ∈ evenFaceSet I →
      faceSign (evenFaceSet I) (oddFaceSet I) * (-1 : ℤ) ^ rankBefore (evenFaceSet I) v =
        (-1 : ℤ) ^ v.val * faceSign ((evenFaceSet I).erase v) (oddFaceSet I))
    (sign_outside_b : ∀ {N : ℕ} {I : Finset (Fin (N + 2))} {v : Fin (N + 2)},
      v ∉ I → v ∈ oddFaceSet I →
      (-1 : ℤ) ^ ((evenFaceSet I \ oddFaceSet I).card) *
        faceSign (evenFaceSet I) (oddFaceSet I) * (-1 : ℤ) ^ rankBefore (oddFaceSet I) v =
        (-1 : ℤ) ^ v.val * faceSign (evenFaceSet I) ((oddFaceSet I).erase v))
    (sign_push : ∀ {N : ℕ} (I : Finset (Fin (N + 1))) (v : Fin (N + 2)),
      faceSign ((evenFaceSet (I.map v.succAboveEmb)).erase v)
        ((oddFaceSet (I.map v.succAboveEmb)).erase v) = faceSign (evenFaceSet I) (oddFaceSet I))
    {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m) :
    cobdry (signedCup hN a a) β =
      ∑ I, ∑ v, if v ∉ I then signedA hN a β I v + signedB hN a β I v else 0 := by
  rw [cobdry, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let push : Finset (Fin (N + 1)) → Finset (Fin (N + 2)) := fun I₀ ↦ I₀.map v.succAboveEmb
  have hPush_inj : Function.Injective push := fun I₁ I₂ h ↦ by
    ext u
    have := Finset.ext_iff.1 h (v.succAbove u)
    simpa [push, Finset.mem_map] using this
  have hRHS :
      (∑ I : Finset (Fin (N + 2)), if v ∉ I then signedA hN a β I v + signedB hN a β I v else 0) =
      ∑ I₀ : Finset (Fin (N + 1)), (signedA hN a β (push I₀) v + signedB hN a β (push I₀) v) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun I₀ _ ↦ push I₀)
      (fun I₀ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp only [push, Finset.mem_map, not_exists, not_and]
        intro u _ h; exact Fin.succAbove_ne v u h⟩)
      (fun _ _ _ _ h ↦ hPush_inj h)
      (fun I hI ↦ by
        have hvI : v ∉ I := (Finset.mem_filter.1 hI).2
        let I₀ : Finset (Fin (N + 1)) := Finset.univ.filter fun u ↦ v.succAbove u ∈ I
        refine ⟨I₀, Finset.mem_univ _, ?_⟩
        ext x
        simp only [push, I₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hx
          have hxv : x ≠ v := fun heq ↦ hvI (heq ▸ hx)
          obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hxv
          exact ⟨u, hu ▸ hx, hu⟩)
      (fun _ _ ↦ rfl)
  rw [hRHS]
  unfold signedCup
  rw [zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I₀ _ ↦ ?_
  have hvI : v ∉ push I₀ := by
    simp only [push, Finset.mem_map, not_exists, not_and]
    intro u _ h; exact Fin.succAbove_ne v u h
  have hEmap := evenFaceSet_map_succAbove I₀ v
  have hOmap := oddFaceSet_map_succAbove I₀ v
  by_cases hI₀ : I₀.card = k + 1 ∧ (evenFaceSet I₀).card = n + 1
  · rw [dite_eq_left hI₀]
    have hCardI : (push I₀).card = k + 1 := by rw [Finset.card_map, hI₀.1]
    have hs : faceSign ((evenFaceSet (push I₀)).erase v) ((oddFaceSet (push I₀)).erase v) =
        faceSign (evenFaceSet I₀) (oddFaceSet I₀) := sign_push I₀ v
    rcases Nat.even_or_odd (rankBefore (push I₀) v) with hEv | hOd
    · have hvE : v ∈ evenFaceSet (push I₀) := mem_evenFaceSet.2 (Or.inr hEv)
      have hvO : v ∉ oddFaceSet (push I₀) := by
        simp only [mem_oddFaceSet, hvI, false_or, Nat.not_odd_iff_even]; exact hEv
      have hEcard : (evenFaceSet (push I₀)).card = n + 2 := by
        have h1 := congrArg Finset.card hEmap
        rw [Finset.card_map, Finset.card_erase_of_mem hvE, hI₀.2] at h1
        have hpos : 0 < (evenFaceSet (push I₀)).card := Finset.card_pos.2 ⟨v, hvE⟩
        omega
      have hB0 : signedB hN a β (push I₀) v = 0 := by simp only [signedB, hvO, and_false, ↓reduceDIte]
      rw [hB0, add_zero]
      simp only [signedA, hCardI, hEcard, hvE, and_self, ↓reduceDIte]
      rw [Finset.erase_eq_of_notMem hvO] at hs
      rw [sign_outside_a hvI hvE, hs, ← mul_assoc]
      congr 1
      congr 1
      · rw [← Category.assoc, faceOfFinset_comp_δ]
        congr 2; exact faceOfFinset_eq_of_eq _ _ hEmap
      · rw [← Category.assoc, faceOfFinset_comp_δ]
        congr 2; exact faceOfFinset_eq_of_eq _ _ (hOmap.trans (Finset.erase_eq_of_notMem hvO))
    · have hvO : v ∈ oddFaceSet (push I₀) := mem_oddFaceSet.2 (Or.inr hOd)
      have hvE : v ∉ evenFaceSet (push I₀) := by
        simp only [mem_evenFaceSet, hvI, false_or, Nat.not_even_iff_odd]; exact hOd
      have hEcard : (evenFaceSet (push I₀)).card = n + 1 := by
        have h1 := congrArg Finset.card hEmap
        rw [Finset.card_map, Finset.erase_eq_of_notMem hvE, hI₀.2] at h1
        exact h1.symm
      have hA0 : signedA hN a β (push I₀) v = 0 := by simp only [signedA, hvE, and_false, ↓reduceDIte]
      rw [hA0, zero_add]
      simp only [signedB, hCardI, hEcard, hvO, and_self, ↓reduceDIte]
      have hdiff : (evenFaceSet (push I₀) \ oddFaceSet (push I₀)).card = n - k := by
        rw [Finset.card_sdiff, Finset.inter_comm, evenFaceSet_inter_oddFaceSet, hEcard, hCardI]
        omega
      rw [Finset.erase_eq_of_notMem hvE] at hs
      rw [← hdiff, sign_outside_b hvI hvO, hs, ← mul_assoc]
      congr 1
      congr 1
      · rw [← Category.assoc, faceOfFinset_comp_δ]
        congr 2; exact faceOfFinset_eq_of_eq _ _ (hEmap.trans (Finset.erase_eq_of_notMem hvE))
      · rw [← Category.assoc, faceOfFinset_comp_δ]
        congr 2; exact faceOfFinset_eq_of_eq _ _ hOmap
  · rw [dite_eq_right hI₀, mul_zero]
    have hA0 : signedA hN a β (push I₀) v = 0 := by
      by_cases h : ((push I₀).card = k + 1 ∧ (evenFaceSet (push I₀)).card = n + 2) ∧
          v ∈ evenFaceSet (push I₀)
      · exfalso; apply hI₀
        have h1 := congrArg Finset.card hEmap
        rw [Finset.card_map, Finset.card_erase_of_mem h.2, h.1.2] at h1
        exact ⟨by have := h.1.1; rw [Finset.card_map] at this; exact this, by omega⟩
      · simp only [signedA, h, ↓reduceDIte]
    have hB0 : signedB hN a β (push I₀) v = 0 := by
      by_cases h : ((push I₀).card = k + 1 ∧ (evenFaceSet (push I₀)).card = n + 1) ∧
          v ∈ oddFaceSet (push I₀)
      · exfalso; apply hI₀
        have hvE : v ∉ evenFaceSet (push I₀) := fun hvE' ↦
          hvI (evenFaceSet_inter_oddFaceSet (push I₀) ▸ Finset.mem_inter.2 ⟨hvE', h.2⟩)
        have h1 := congrArg Finset.card hEmap
        rw [Finset.card_map, Finset.erase_eq_of_notMem hvE, h.1.2] at h1
        exact ⟨by have := h.1.1; rw [Finset.card_map] at this; exact this, by omega⟩
      · simp only [signedB, h, ↓reduceDIte]
    rw [hA0, hB0, add_zero]

end HigherToposTheory.WielandTower
