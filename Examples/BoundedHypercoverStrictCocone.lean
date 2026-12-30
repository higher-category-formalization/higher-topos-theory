module

import HigherToposTheory.Chapter7.BoundedHypercoverStrictCocone
import all Examples.BoundedHypercoverColimit

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverIndex HypercoverIndexExample HypercoverInitiality

noncomputable section

private abbrev Site := Codiscrete Bool
private abbrev J : GrothendieckTopology Site := ⊥
private abbrev X : Site := ⟨false⟩

private abbrev matchesEndpoints (i : BoundedSplitHypercover.Index J X) : Prop :=
  let x := boundedVertex J X i
  let q := strictConeAt J X x
  SSet.functionSpaceVertexEquiv (siteOp (C := Site)) spaces.{0} (colimitConeDiagram q) =
      (smallInclusion (ObjectClass.split J X) ≫ completedPresheafProjection).app (op ⦋0⦌) x ∧
    colimitConeApex q = (boundedToSpaces J X).app (op ⦋0⦌) x ∧ IsColimitDiagram q

/-- In the bounded moving fixture, the strict cocones have the original
presheaf and colimit endpoints while the two original refinement edges are distinct. -/
theorem strictConeAt_movingEndpoints :
    ∃ (i j : BoundedSplitHypercover.Index J X) (r s : decode (ObjectClass.split J X) i ⟶ decode (ObjectClass.split J X) j),
      (boundedToSpaces J X).app (op ⦋1⦌) (boundedRefinement J X r) ≠
        (boundedToSpaces J X).app (op ⦋1⦌) (boundedRefinement J X s) ∧
      matchesEndpoints i ∧ matchesEndpoints j := by
  obtain ⟨i, j, r, s, h⟩ := bounded_moving_refinements
  have hm (k : BoundedSplitHypercover.Index J X) : matchesEndpoints k :=
    ⟨strictConeAt_base J X _, strictConeAt_apex J X _, isColimitDiagram_strictConeAt J X _⟩
  exact ⟨i, j, r, s, h, hm i, hm j⟩

end

end HigherToposTheory.HoyoisTestSpaceNaturality
