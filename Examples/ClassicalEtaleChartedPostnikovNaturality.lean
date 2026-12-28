module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedPostnikovNaturality
import all Examples.ClassicalEtalePostnikovNaturality
import all Examples.ClassicalEtaleCech

/-! The transported Postnikov radial square on the original moving Boolean test. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HoyoisFullDHI HoyoisTestSpaceNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem movingChartedPostnikovCoefficient :
    let X := movingBase
    let Y := discreteKan Bool
    let h : TruncatedTest Y := ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
      f ≠ g ∧
      let a := op ((strictToRefinementClass X).obj b)
      let i := originalPostnikovToSource X Y h ≪≫ (chartedPostnikovToSource X Y h).symm
      liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map boolFlip)).app a) ≫
          connectedPostnikovRadial X Y h a ≫ i.hom =
        connectedPostnikovRadial X Y h a ≫ i.hom ≫ postnikovWeakTestMap X boolFlip h h := by
  obtain ⟨b, f, g, hfg, _⟩ := movingCechRefinements
  exact ⟨boolFlip_edge_ne_id, b, f, g, hfg,
    stipulatedRadial_in_chartedCoordinates movingBase boolFlip _ _ _⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
