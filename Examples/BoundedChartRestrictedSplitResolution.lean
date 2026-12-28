module

import HigherToposTheory.Chapter7.BoundedChartRestrictedSplitResolution
import Examples.HypercoverFiniteRefinement

/-! The two-point covering sieve admits a bounded refinement by proper open charts. -/

open CategoryTheory Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.HypercoverFiniteRefinementExample

open BoundedSplitHypercover SplitHypercoverResolution.ChartRestricted

private abbrev pointCharts : ObjectProperty (Opens Bool) := Small

private instance : pointCharts.ι.IsCoverDense (Opens.grothendieckTopology Bool) where
  is_cover V := by
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    have h : pt x ≤ V := by
      intro y hy
      rw [show y = x from hy]
      exact hx
    let g : pt x ⟶ V := homOfLE h
    exact ⟨pt x, g, Presieve.in_coverByImage pointCharts.ι (Y := ⟨pt x, small_pt x⟩) g, rfl⟩

/-- The decoded cover factors through the original proper covering sieve, and hence
still has no vertex over the entire two-point space. -/
theorem boundedPointChartRefinement :
    ∃ (i : Index (Opens.grothendieckTopology Bool) ⊤)
      (r : family (Opens.grothendieckTopology Bool) ⊤ i ⟶ F),
      r ≫ f = i.val.aug ∧ ChartGenerated pointCharts (family _ _ i) ∧
        IsEmpty (Δ[0] ⟶ (family _ _ i).obj (op ⊤)) := by
  obtain ⟨i, r, hr, hi⟩ :=
    exists_bounded_chartGenerated_refinement pointCharts _ f f_strictLocalAcyclic
  exact ⟨i, r, hr, hi, ⟨fun v ↦ no_global_vertex (v ≫ r.app (op ⊤))⟩⟩

end HigherToposTheory.HypercoverFiniteRefinementExample
