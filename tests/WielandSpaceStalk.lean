module

import HigherToposTheory.Chapter7.WielandSpaceStalk

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

-- A caller can verify the printed criterion on a colimit cone of its own choosing.
example (p : ℕ) [Fact p.Prime] {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (f : Edge F G) {Q} (hQ : IsColimitTransformation
      (uncurry (SSet.yonedaEquiv.symm
        ((f.map (wielandInfinitySheaves p).ι).map ((pre (spaceStalkTower p)).app spaces)).edge)) Q)
    (h : IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex TowerIndex))) :
    IsNConnective ⊤ f := by
  obtain ⟨R, hR, hr⟩ := spaceStalk_colimitTransformation p f
  have e := hR.inducesColimitEquivalence_iff.1 (hQ.inducesColimitEquivalence_iff.2 h)
  rw [hr] at e
  apply isInfinityConnective_of_isIso_spaceStalk p f
  exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)
    (show IsEquivalenceEdge _ from e)
