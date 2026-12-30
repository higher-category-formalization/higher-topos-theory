module

import HigherToposTheory.Chapter7.CompletedHypercoverColimit
import HigherToposTheory.Chapter6.AdjunctionCounits
import all Examples.BoundedHypercoverColimit

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality SliceClassification

noncomputable section

/-- The coherent cocone is natural at each of the two original parallel
refinements that induce distinct strict colimit edges. -/
private theorem completedColimitHomotopy_moves :
    ∃ (i j : BoundedSplitHypercover.Index J base)
      (r s : decode splitClass i ⟶ decode splitClass j),
      (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
      ∀ t : decode splitClass i ⟶ decode splitClass j,
        let H := boundedCompletedColimitHomotopy J base
        let e := Edge.mk' (boundedRefinement J base t)
        homMk (e.map (smallInclusion splitClass ≫ completedPresheafProjection)) ≫ homMk (homEdge H _) =
          homMk (homEdge H _) ≫ homMk (e.map (boundedToSpaces J base ≫ testPresheaf Site)) := by
  obtain ⟨i, j, r, s, hrs⟩ := bounded_moving_refinements
  exact ⟨i, j, r, s, hrs, fun _ ↦ homEdge_naturality _ _⟩

end

end HigherToposTheory.HypercoverIndexExample
