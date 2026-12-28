module

import HigherToposTheory.Chapter7.BoundedHypercoverProSpace
import all Examples.BoundedHypercoverColimit

open CategoryTheory Opposite SSet
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit HypercoverInitiality
open ToposShape

/-- The two original refinements give distinct Kan-stage edges. At each of their endpoints the
mapping diagram is corepresented by the strict colimit after Ex∞. The representing functor of
the resulting pro-space computes the colimit at every Kan test. -/
private theorem boundedProSpace_moving_refinements (K : KanCat.{0}) :
    ∃ (i j : BoundedSplitHypercover.Index J base)
      (r s : decode splitClass i ⟶ decode splitClass j),
      (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
      (∀ k ∈ ({i, j} : Set (BoundedSplitHypercover.Index J base)),
        IsCorepresentedInSmallSpaces (spaces.ofKan (toKan.obj (complete (decode splitClass k))))
          (boundedMappingDiagram J base ≫
            evalAtVertex (opObjEquiv.symm (boundedVertex J base k)) spaces.{0})) ∧
      IsColimitDiagram (boundedMappingCone J base ≫ evalAtVertex (spaces.ofKan K) spaces.{0}) ∧
      (opObjEquiv (boundedProVertex J base)).val = colimitConeApex (boundedMappingCone J base) := by
  obtain ⟨i, j, r, s, hrs⟩ := bounded_moving_refinements
  exact ⟨i, j, r, s, hrs, fun k _ ↦ boundedMappingDiagram_stage J base k,
    boundedMappingCone_eval J base (spaces.ofKan K), boundedProVertex_functor J base⟩

end HigherToposTheory.HypercoverIndexExample
