module

import HigherToposTheory.Chapter7.SplitHypercoverProjectiveCofibrancy
import Examples.SplitHypercoverResolution

open CategoryTheory Opposite SSet TopologicalSpace

namespace HigherToposTheory.SplitHypercoverResolutionExample

open HypercoverFiniteRefinement HypercoverFiniteRefinementExample

attribute [local instance] kanQuillenModelCategory

/-- The split refinement on the two-point open-set site is projectively
cofibrant and still has no section over the whole site. -/
theorem exists_projectivelyCofibrant_refinement_no_section :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (q : W ⟶ G),
      IsSplitHypercover (Opens.grothendieckTopology Bool) q ∧
      IsProjectivelyCofibrant W ∧ IsEmpty (G ⟶ W) := by
  obtain ⟨W, q, _, ℓ, hq, _, _, _⟩ := refinement_exists
  exact ⟨W, q, hq, hq.isProjectivelyCofibrant, ⟨refinement_no_global_section ℓ⟩⟩

end HigherToposTheory.SplitHypercoverResolutionExample
