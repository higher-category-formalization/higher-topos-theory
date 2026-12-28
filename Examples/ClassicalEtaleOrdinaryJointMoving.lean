module

import all HigherToposTheory.Chapter7.ClassicalEtaleOrdinaryJointColimit
import all Examples.ClassicalEtaleJointColimitMoving

/-! The ordinary comparison on the same Boolean interval and original joint Čech leg. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CoherentHypercoverIndex HypercoverIndex
open scoped HigherToposTheory.HypercoverExInfinity

set_option maxHeartbeats 900000

private theorem movingOrdinaryJointTriangle :
    let X := movingBase
    let Y := discreteKan Bool
    let k := jointTestsInclusion.{0}
    let i := jointLiftedInclusion X
    let A := liftTests (ordinaryEtaleTests X)
    let P := liftTests (coherentPostnikovTests X)
    let β := edgeULiftUp.{2} booleanCoefficientEdge
    let v : (jointUL.obj FinitePostnikovTests.{0}) _⦋0⦌ := ULift.up (testVertex Y booleanTruncated)
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget)
      (d : BoundedSplitHypercover.Index (topology X) (⊤_ (Site X)))
      (hd : IsConnectedAffineHypercover X (decode (etaleSplitClass X) d)),
      f ≠ g ∧ Nonempty (decode (etaleSplitClass X) d ⟶ b.obj) ∧
      ∃ (R : jointUL.{0}.obj spaces.{0} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{1})
        (e : Edge (functionSpaceVertexEquiv _ _ P) (colimitConeApex (jointSourceCocone X R k)))
        (c : Edge (functionSpaceVertexEquiv _ _ A) (colimitConeApex (jointSourceCocone X R k)))
        (H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Y)),
        let Q := jointSourceCocone X R k
        let j := jointCodeVertex X d hd
        let c' := c.ofEq rfl (jointSourceCocone_apex X R k)
        IsColimitDiagram Q ∧ IsIso (homMk c) ∧
        homMk c = (liftedOrdinaryToPostnikov X).hom ≫ homMk e ∧
        (colimitConeLeg (Q ≫ evalAtVertex v spaces.{1}) j).edge =
          (colimitConeLeg (source X Y) (i.app (op ⦋0⦌) j)).edge ∧
        coefficientInterval H = liftedStrictCoefficient boolFlip ≫ R ∧
        (β.map (jointApexTests X R)).edge =
          (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge ∧
        homMk (β.map A) ≫ homMk (functionSpaceEdgeValue c' v) =
          homMk (functionSpaceEdgeValue c' v) ≫ homMk (β.map (jointApexTests X R)) := by
  obtain ⟨hn, b, f, g, d, hd, hfg, hr, R, e, H, hQ, he, hj, hH, hi⟩ := movingJointTestColimit
  obtain ⟨_, c, _, hc, hci, _⟩ := ordinaryTestTriangle movingBase e he
  rw [jointSourceCocone_apex, Equiv.symm_apply_apply] at hi
  refine ⟨hn, b, f, g, d, hd, hfg, hr, R, e, c, H, hQ, hci, hc, hj, hH,
    jointTestMappedEdge (X := movingBase) (R := R) booleanCoefficientEdge H hi, ?_⟩
  exact functionSpaceEdgeValue_naturality
    (c.ofEq rfl (jointSourceCocone_apex movingBase R jointTestsInclusion.{0}))
    (edgeULiftUp booleanCoefficientEdge)


end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
