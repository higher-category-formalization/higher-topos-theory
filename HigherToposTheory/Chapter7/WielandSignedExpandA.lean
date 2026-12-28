module

public import HigherToposTheory.Chapter7.WielandSignedCup
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import Mathlib.Order.Interval.Finset.Fin

/-!
# Expanding the even face of the signed cup product

Adapted from the even-face expansion in windshower's `SimplicialSteenrodSquares`.
The index of the deleted vertex in the face determines its coboundary sign.
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

private lemma rankBefore_orderEmbOfFin {r N : ℕ} (S : Finset (Fin (N + 1)))
    (hS : S.card = r) (i : Fin r) :
    rankBefore S (S.orderEmbOfFin hS i) = i.val := by
  unfold rankBefore
  conv => lhs; arg 1; arg 2; rw [← Finset.map_orderEmbOfFin_univ S hS]
  rw [Finset.filter_map, Finset.card_map, ← Fin.card_Iio i]
  congr 1
  ext j
  simp

private lemma signed_cobdry_faceOfFinset {n N : ℕ} {m : SimplexCategory}
    (S : Finset (Fin (N + 1))) (hS : S.card = n + 2)
    (β : ⦋N⦌ ⟶ m) (a : (⦋n⦌ ⟶ m) → ℤ) :
    cobdry a (faceOfFinset S hS ≫ β) =
      ∑ v : Fin (N + 1), if hv : v ∈ S then
        (-1 : ℤ) ^ rankBefore S v *
          a (faceOfFinset (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; omega) ≫ β)
      else 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · conv => rhs; arg 1; rw [← Finset.map_orderEmbOfFin_univ S hS]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    erw [dite_eq_left (S.orderEmbOfFin_mem hS i), rankBefore_orderEmbOfFin, zsmul_eq_mul,
      Int.cast_id, ← Category.assoc, δ_comp_faceOfFinset]
    rfl
  · intro v _ hv
    simp only [hv, ↓reduceDIte]

/-- Expand the first coboundary by deleting each vertex of the even face. -/
public theorem signed_expand_a {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m) :
    signedCup (p := n + 1) (q := n) (k := k) (N := N + 1) (by omega) (cobdry a) a β =
      ∑ I, ∑ v, signedA hN a β I v := by
  unfold signedCup
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hI : I.card = k + 1 ∧ (evenFaceSet I).card = n + 2
  · rw [dite_eq_left hI, signed_cobdry_faceOfFinset (evenFaceSet I) hI.2 β a,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ evenFaceSet I
    · simp only [signedA, hI, hv, and_self, ↓reduceDIte, mul_assoc]
    · simp only [signedA, hv, and_false, ↓reduceDIte, zero_mul, mul_zero]
  · rw [dite_eq_right hI]
    exact (Finset.sum_eq_zero fun v _ ↦ by simp only [signedA, hI, false_and, ↓reduceDIte]).symm

end HigherToposTheory.WielandTower
