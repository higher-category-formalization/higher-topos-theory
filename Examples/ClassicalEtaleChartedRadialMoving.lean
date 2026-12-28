module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovRadialTransport
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedApexNaturality
import all Examples.ClassicalEtaleCech
import all Examples.ClassicalEtalePostnikovNaturality

/-! Moving original chart on the actual nonidentity Boolean coefficient. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality
  HoyoisFullDHI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem movingChartedRadial :
    let X := movingBase
    let Y := discreteKan Bool
    let h : TruncatedTest Y := ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
      f ≠ g ∧
      let a := op ((strictToRefinementClass X).obj b)
      let t := (connectedClassicalTestMap X (kanTestToHomotopy.map boolFlip)).app a
      let i := originalPostnikovToSource X Y h ≪≫ (chartedPostnikovToSource X Y h).symm
      liftTestTypes.map t ≫ connectedPostnikovRadial X Y h a ≫ i.hom =
        liftTestTypes.map t ≫ chartedPostnikovRadial X Y h a := by
  obtain ⟨b, f, g, hfg, _⟩ := movingCechRefinements
  exact ⟨boolFlip_edge_ne_id, b, f, g, hfg,
    congrArg (_ ≫ ·) (chartedPostnikovRadial_transport movingBase _ _ _)⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
