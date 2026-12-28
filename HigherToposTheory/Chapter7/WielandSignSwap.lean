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

end HigherToposTheory.WielandTower
