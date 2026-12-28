module

public import HigherToposTheory.Chapter7.WielandSignedCup

/-!
# Swapping the faces of a signed overlap product
-/

public section

namespace HigherToposTheory.WielandTower

variable {α : Type*} [LinearOrder α]

/-- Each pair of vertices from disjoint blocks crosses in exactly one order. -/
theorem crossings_swap (X Y : Finset α) (h : Disjoint X Y) :
    crossings X Y + crossings Y X = X.card * Y.card := by
  unfold crossings
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := Y), ← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ X, ∑ _y ∈ Y, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases lt_or_gt_of_ne (Finset.disjoint_iff_ne.mp h x hx y hy) with hxy | hyx
      · simp [hxy, hxy.not_gt]
      · simp [hyx, hyx.not_gt]
    _ = _ := by simp

/-- Swapping faces exchanges their exclusive blocks, leaving the overlap fixed. -/
theorem faceSign_swap (E O : Finset α) :
    faceSign O E = (-1 : ℤ) ^ ((E \ O).card * (O \ E).card) * faceSign E O := by
  have h : Disjoint (E \ O) (O \ E) := Finset.sdiff_disjoint.mono_right Finset.sdiff_subset
  unfold faceSign
  rw [← crossings_swap _ _ h, add_comm, pow_add, mul_assoc, ← mul_pow]
  simp

end HigherToposTheory.WielandTower
