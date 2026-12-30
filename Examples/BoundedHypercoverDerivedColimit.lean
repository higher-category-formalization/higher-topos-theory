module

import all HigherToposTheory.Chapter7.BoundedHypercoverDerivedColimit
import all Examples.BoundedHypercoverColimitPrism

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality SliceClassification

noncomputable section

/-- A single mate of the universal completed cocone respects the two
original distinct bounded refinements. Both original stages satisfy
the whole strict prism equality, and the mate is pointwise invertible. -/
private theorem completedColimitIdentification_moves :
    ∃ (i j : BoundedSplitHypercover.Index J base)
      (r s : decode splitClass i ⟶ decode splitClass j)
      (H : SSet.Homotopy (intrinsicColimit J base) (boundedToSpaces J base)),
      (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
      checkedPrism i ∧ checkedPrism j ∧
      (∀ x, IsIso (homMk (homEdge H x))) ∧
      ∀ t : decode splitClass i ⟶ decode splitClass j,
        let e := Edge.mk' (boundedRefinement J base t)
        homMk (e.map (intrinsicColimit J base)) ≫ homMk (homEdge H _) =
          homMk (homEdge H _) ≫ homMk (e.map (boundedToSpaces J base)) := by
  obtain ⟨i, j, r, s, hrs, hi, hj⟩ := boundedColimitPrism_moves
  obtain ⟨H, hh⟩ := exists_boundedColimitMate J base
  exact ⟨i, j, r, s, H, hrs, hi, hj, hh, fun _ ↦ homEdge_naturality H _⟩

end

end HigherToposTheory.HypercoverIndexExample
