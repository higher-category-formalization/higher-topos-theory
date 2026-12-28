module

import all HigherToposTheory.Chapter7.ClassicalEtaleNamedEvaluationAction
import all HigherToposTheory.Chapter7.ClassicalEtaleNamedSourceAction
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovRadialTransport

/-! Coefficient naturality of the charted replacement on the actual Postnikov tests. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HoyoisFullDHI HoyoisTestSpaceNaturality

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private theorem chartedOriginalApex_natural {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    liftedEvalApexMap X f ≫ πEdge (chartedApex X Z) =
      πEdge (chartedApex X Y) ≫ sourceApexMap X f := by
  let D := fixedGlobalSectionsSiteData (topology X)
  have h := chartedBoundedApex_naturality X D.I D.hIcof D.hIw D.dI
    (terminalIsTerminal (C := Site X)) f
  dsimp only at h
  have hEval := chartedEvalApexMap_eq X f
  unfold chartedEvaluatedApexMap namedEvaluatedApexMap at hEval
  dsimp only at hEval
  rw [hEval, chartedSourceApexMap_eq] at h
  exact h

private theorem chartedPostnikovRadial_natural {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z) (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a) ≫
        chartedPostnikovRadial X Z hz a =
      chartedPostnikovRadial X Y hy a ≫ postnikovWeakTestMap X f hy hz :=
  chartedPostnikovRadial_coefficient X f hy hz (chartedOriginalApex_natural X f) a

private theorem stipulatedRadial_in_chartedCoordinates {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z) (a : (OriginalIndex X)ᵒᵖ) :
    let t (K : KanCat.{u}) (h : TruncatedTest K) :=
      originalPostnikovToSource X K h ≪≫ (chartedPostnikovToSource X K h).symm
    liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a) ≫
        connectedPostnikovRadial X Z hz a ≫ (t Z hz).hom =
      connectedPostnikovRadial X Y hy a ≫ (t Y hy).hom ≫ postnikovWeakTestMap X f hy hz := by
  dsimp only
  rw [chartedPostnikovRadial_transport, ← Category.assoc (connectedPostnikovRadial X Y hy a),
    chartedPostnikovRadial_transport]
  exact chartedPostnikovRadial_natural X f hy hz a

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
