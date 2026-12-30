module

import all HigherToposTheory.Chapter7.BoundedHypercoverColimitPrism
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all Examples.BoundedHypercoverColimit

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality

noncomputable section

/-- Equality of the whole prisms at the decoded representative. -/
private abbrev checkedPrism (i : BoundedSplitHypercover.Index J base) : Prop :=
  let x := boundedVertex J base i
  sitePrism J base x = coneEdgeShape (siteOp (C := Site)) ≫ strictConeAt J base x

/-- Both stages of the two distinct original coded refinements satisfy the
whole prism equality. -/
private theorem boundedColimitPrism_moves :
    ∃ (i j : BoundedSplitHypercover.Index J base)
      (r s : decode splitClass i ⟶ decode splitClass j),
      (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
      checkedPrism i ∧ checkedPrism j := by
  obtain ⟨i, j, r, s, hrs⟩ := bounded_moving_refinements
  exact ⟨i, j, r, s, hrs, boundedStrictCoconePrismReadback J base _,
    boundedStrictCoconePrismReadback J base _⟩

end

end HigherToposTheory.HypercoverIndexExample
