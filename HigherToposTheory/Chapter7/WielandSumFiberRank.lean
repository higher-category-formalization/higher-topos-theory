module

public import HigherToposTheory.Chapter7.WielandVertexMixLaws

/-!
# A rank bound from vertex evaluations

In the unshifted comparison for HTT Warning 7.2.2.31, vanishing of all
two-by-two minors of the evaluation matrix forces at most one nonzero
pointed degree-zero class.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open VertexMix

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

private theorem exists_ev_one {a : PointH z 0} (ha : a ≠ 0) :
    ∃ x, ev a x = 1 := by
  by_contra h
  apply ha
  apply ev_ext
  intro x
  rw [ev_zero]
  have hz : ∀ t : ZMod 2, t ≠ 1 → t = 0 := by decide
  exact hz _ fun hx => h ⟨x, hx⟩

/-- Two nonzero classes with proportional vertex evaluations agree over the binary field. -/
theorem eq_of_cross {a b : PointH z 0} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ x y, ev a x * ev b y = ev b x * ev a y) : a = b := by
  obtain ⟨x, hx⟩ := exists_ev_one ha
  obtain ⟨y, hy⟩ := exists_ev_one hb
  have hxy := h x y
  rw [hx, hy, one_mul] at hxy
  have hb₁ : ev b x = 1 := by
    have left : ∀ s t : ZMod 2, 1 = s * t → s = 1 := by decide
    exact left _ _ hxy
  apply ev_ext
  intro u
  simpa only [hx, hb₁, one_mul] using (h x u).symm

/-- If all evaluation minors vanish, a single class accounts for every nonzero class. -/
theorem small_of_cross (z : Z _⦋0⦌)
    (h : ∀ a b : PointH z 0, ∀ x y, ev a x * ev b y = ev b x * ev a y) :
    ∃ u : PointH z 0, ∀ a, a = 0 ∨ a = u := by
  by_cases hu : ∃ u : PointH z 0, u ≠ 0
  · obtain ⟨u, hu⟩ := hu
    refine ⟨u, fun a => ?_⟩
    exact or_iff_not_imp_left.mpr fun ha => eq_of_cross ha hu (h a u)
  · exact ⟨0, fun a => Or.inl (Classical.byContradiction fun ha => hu ⟨a, ha⟩)⟩

end HigherToposTheory.WielandTower.SumFiber
