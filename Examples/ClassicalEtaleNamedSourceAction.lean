module

import all HigherToposTheory.Chapter7.ClassicalEtaleNamedSourceAction
import all HigherToposTheory.Chapter7.ClassicalEtaleSourceCoefficientApex
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleProObject
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all Examples.ClassicalEtaleCech
import all Examples.ClassicalEtalePostnikovNaturality
import all Examples.ClassicalEtalePostnikovAnchoredCoefficient

/-! Boolean negation on the original full source apex over Spec ℤ. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality

noncomputable section

/-- At the common source of two distinct Čech refinements, the represented
Boolean action reaches the full source apex through the original comparison. -/
private theorem movingFullSourceAction :
    let X := movingBase
    let Y := discreteKan Bool
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
      f ≠ g ∧
      let a := op ((strictToRefinementClass X).obj b)
      let t := (connectedClassicalTestMap X (kanTestToHomotopy.map boolFlip)).app a
      let r := liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫
        (connectedSourceIso X Y).hom
      let i := (sourceApexIso X Y).hom
      liftTestTypes.map t ≫ r ≫ i =
        r ≫ i ≫ spacesπ₀.map (fullSourceApexCoefficient (topology X) (⊤_ (Site X)) boolFlip) := by
  obtain ⟨hne, b, f, g, hfg, h, _⟩ := movingAnchoredCoefficient
  refine ⟨hne, b, f, g, hfg, ?_⟩
  dsimp only
  rw [← Category.assoc, h, Category.assoc, sourceApexMap_full]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
