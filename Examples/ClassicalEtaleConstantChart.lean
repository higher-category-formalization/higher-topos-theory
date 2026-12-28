module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.BoundedHypercoverKanTestNaturality
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafChartUnit
import all HigherToposTheory.Chapter7.HypercoverReflectorFinality
import all HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import all HigherToposTheory.Chapter7.ClassicalEtaleConstantChart
import all Examples.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all Examples.ClassicalEtaleCech

/-! The original moving Spec ℤ chart and Boolean coefficient. -/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open LocalModelStructure StrictSimplicialDiagrams RestrictionEquivalence SliceClassification EnrichedFunctorCategory

universe u

noncomputable section

open SmallEtaleLimitSite SmallEtaleLimitSite.ClassicalEtaleRestriction in
/-- The completed chart unit intertwines the same nonidentity Boolean edge over Spec ℤ. -/
private theorem movingCompletedConstantTest :
    let X := movingBase
    let hX := terminalIsTerminal (C := Site X)
    let e := spacesEdgeOfHom boolFlip
    e.edge ≠ (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
      homMk (e.map (testPresheaf (Site X))) ≫
          homMk (homEdge (completedConstantTestUnit hX) (spaces.ofKan (discreteKan Bool))) =
        homMk (homEdge (completedConstantTestUnit hX) (spaces.ofKan (discreteKan Bool))) ≫
          homMk (e.map (completedConstantTest hX)) :=
  ⟨boolFlip_edge_ne_id, homEdge_naturality _ _⟩

end

end HigherToposTheory.HoyoisTestSpaceNaturality
