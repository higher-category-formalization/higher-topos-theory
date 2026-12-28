module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleProObject
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedZeroTensorSource
import all Examples.ClassicalEtaleCech
import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all Examples.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-! The original moving Spec ℤ chart and Boolean coefficient. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

open EtaleSchemeComponents in
/-- The actual moving Čech chart reads the coefficient action on the original scheme
radial, and the same chart tests the remaining Postnikov square. -/
private theorem movingAnchoredCoefficient :
    let X := movingBase
    let Y := discreteKan Bool
    let h : TruncatedTest Y := ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
      f ≠ g ∧
      let a := op ((strictToRefinementClass X).obj b)
      let t := (connectedClassicalTestMap X (kanTestToHomotopy.map boolFlip)).app a
      let r := liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫
        (connectedSourceIso X Y).hom
      liftTestTypes.map t ≫ r = r ≫ sourceApexMap X boolFlip ∧
      (liftedEvalApexMap X boolFlip ≫ πEdge (chosenApex X Y) =
        πEdge (chosenApex X Y) ≫ sourceApexMap X boolFlip →
        liftTestTypes.map t ≫ connectedPostnikovRadial X Y h a =
          connectedPostnikovRadial X Y h a ≫ postnikovWeakTestMap X boolFlip h h) := by
  obtain ⟨b, f, g, hfg, _⟩ := movingCechRefinements
  refine ⟨boolFlip_edge_ne_id, b, f, g, hfg, ?_, ?_⟩
  · exact (connectedSourceIso_coefficient movingBase boolFlip _).trans (Category.assoc _ _ _).symm
  · intro h
    exact actualPostnikov_radial_of_source_square movingBase boolFlip _ _ h _

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
