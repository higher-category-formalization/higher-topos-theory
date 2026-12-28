module

public import HigherToposTheory.Chapter7.WielandCrossings
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Boundary signs outside the overlap

Deleting an exclusive vertex changes the shuffle sign by its crossings.
Together with the sign inside its face this gives the ambient boundary sign.
-/

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod Finset

variable {N : ℕ} {I : Finset (Fin (N + 2))} {v : Fin (N + 2)}

private lemma rank_partition {E O : Finset (Fin (N + 2))} (h : E ∪ O = univ)
    (v : Fin (N + 2)) : ((E \ O).filter (· < v)).card + rankBefore O v = v.val := by
  unfold rankBefore
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
    sdiff_union_self_eq_union, h, ← Fin.card_Iio v]
  congr 1
  ext x
  simp

private lemma sdiff_erase_of_absent {E O : Finset (Fin (N + 2))} (hv : v ∉ E) :
    E \ O.erase v = E \ O := by
  have h : v ∉ E \ O := fun hx => hv (mem_sdiff.mp hx).1
  simpa only [erase_eq_of_notMem hv, erase_eq_of_notMem h] using
    (erase_sdiff_distrib E O v).symm

/-- Deleting an even-face vertex outside the overlap contributes its ambient sign. -/
public theorem sign_outside_a (hv : v ∉ I) (he : v ∈ evenFaceSet I) :
    faceSign (evenFaceSet I) (oddFaceSet I) * (-1 : ℤ) ^ rankBefore (evenFaceSet I) v =
      (-1 : ℤ) ^ v.val * faceSign ((evenFaceSet I).erase v) (oddFaceSet I) := by
  have ho : v ∉ oddFaceSet I := fun h =>
    hv (evenFaceSet_inter_oddFaceSet I ▸ mem_inter.mpr ⟨he, h⟩)
  have hc := crossings_insert_left (Y := oddFaceSet I \ evenFaceSet I)
    (notMem_erase v (evenFaceSet I \ oddFaceSet I))
  rw [insert_erase (mem_sdiff.mpr ⟨he, ho⟩)] at hc
  have hr := rank_partition ((union_comm _ _).trans (evenFaceSet_union_oddFaceSet I)) v
  unfold faceSign
  rw [erase_sdiff_comm, sdiff_erase_of_absent ho, hc, pow_add, mul_assoc, ← pow_add, hr,
    mul_comm]

/-- For the odd face the degree sign cancels the extra crossings after the vertex. -/
public theorem sign_outside_b (hv : v ∉ I) (ho : v ∈ oddFaceSet I) :
    (-1 : ℤ) ^ (evenFaceSet I \ oddFaceSet I).card * faceSign (evenFaceSet I) (oddFaceSet I) *
      (-1 : ℤ) ^ rankBefore (oddFaceSet I) v =
        (-1 : ℤ) ^ v.val * faceSign (evenFaceSet I) ((oddFaceSet I).erase v) := by
  have he : v ∉ evenFaceSet I := fun h =>
    hv (evenFaceSet_inter_oddFaceSet I ▸ mem_inter.mpr ⟨h, ho⟩)
  let X := evenFaceSet I \ oddFaceSet I
  have hc := crossings_insert_right (X := X) (notMem_erase v (oddFaceSet I \ evenFaceSet I))
  rw [insert_erase (mem_sdiff.mpr ⟨ho, he⟩)] at hc
  have split : (X.filter (· < v)).card + (X.filter (v < ·)).card = X.card := by
    have h : X.filter (fun x => ¬ x < v) = X.filter (v < ·) := by
      refine filter_congr fun x hx => ?_
      have hne : x ≠ v := fun e => he (e ▸ (mem_sdiff.mp hx).1)
      exact not_lt.trans ⟨fun h => lt_of_le_of_ne h hne.symm, le_of_lt⟩
    rw [← h, card_filter_add_card_filter_not]
  have hr : (X.filter (· < v)).card + rankBefore (oddFaceSet I) v = v.val :=
    rank_partition (evenFaceSet_union_oddFaceSet I) v
  have exp (c : ℕ) : X.card + (c + (X.filter (v < ·)).card) + rankBefore (oddFaceSet I) v =
      2 * (X.filter (v < ·)).card + (v.val + c) := by omega
  unfold faceSign
  rw [erase_sdiff_comm, sdiff_erase_of_absent he, hc, ← pow_add, ← pow_add, exp,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_add]

end HigherToposTheory.WielandTower
