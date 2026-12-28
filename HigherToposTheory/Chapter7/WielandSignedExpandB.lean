module

public import HigherToposTheory.Chapter7.WielandSignedCup
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The odd-face term of the signed cup differential

Adapted from the expansion of the second factor in windshower's
`SimplicialSteenrodSquares`. The alternating sign uses the position of the
deleted vertex in the odd face.
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

/-- Expand the coboundary in the second factor, including the degree sign. -/
public theorem signed_expand_b {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m) :
    (-1 : ℤ) ^ (n - k) * signedCup (p := n) (q := n + 1) (k := k) (N := N + 1)
      (by omega) a (cobdry a) β = ∑ I, ∑ v, signedB hN a β I v := by
  unfold signedCup
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hI : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1
  · have hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n + 1)
      (k := k) (N := N + 1) (by omega) hI.1 hI.2
    rw [dite_eq_left hI, cobdry, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ (oddFaceSet I))]
    · refine Finset.sum_bij (fun i _ ↦ (oddFaceSet I).orderEmbOfFin hO i)
        (fun i _ ↦ Finset.orderEmbOfFin_mem _ hO i)
        (fun _ _ _ _ h ↦ ((oddFaceSet I).orderEmbOfFin hO).injective h)
        (fun v hv ↦ by
          have : v ∈ Set.range ((oddFaceSet I).orderEmbOfFin hO) := by
            rw [Finset.range_orderEmbOfFin]; exact hv
          obtain ⟨i, rfl⟩ := this
          exact ⟨i, Finset.mem_univ _, rfl⟩) ?_
      intro i _
      have hr : rankBefore (oddFaceSet I) ((oddFaceSet I).orderEmbOfFin hO i) = i.val := by
        unfold rankBefore
        conv_lhs => arg 1; arg 2; rw [← Finset.map_orderEmbOfFin_univ _ hO]
        rw [Finset.filter_map, Finset.card_map, ← Fin.card_Iio i]
        congr 1
        ext j
        simp
      simp only [signedB, hI, Finset.orderEmbOfFin_mem, and_self, ↓reduceDIte, hr,
        ← Category.assoc, δ_comp_faceOfFinset, zsmul_eq_mul, Int.cast_id]
      ac_rfl
    · intro v _ hv
      simp [signedB, hv]
  · rw [dite_eq_right hI, mul_zero]
    exact (Finset.sum_eq_zero fun v _ ↦ by simp [signedB, hI]).symm

end HigherToposTheory.WielandTower
