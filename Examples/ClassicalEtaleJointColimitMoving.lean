module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointTestColimit
import all Examples.ClassicalEtaleJointTestMoving

/-! Boolean negation at a joint refinement of the original moving Čech chart. -/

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

private abbrev jointCodeVertex (X : Scheme.{u})
    (d : BoundedSplitHypercover.Index (topology X) (⊤_ (Site X)))
    (hd : IsConnectedAffineHypercover X (decode (etaleSplitClass X) d)) :
    (liftedJointIndex X) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm ⟨simplicialNerveVertex (complete (decode (etaleSplitClass X) d)),
    (mem_fullSubcategory_obj_zero _ _).2 ⟨d, hd, rfl⟩⟩)

private theorem movingJointTestColimit :
    let X := movingBase
    let Y := discreteKan Bool
    let k := jointTestsInclusion.{0}
    let i := jointLiftedInclusion X
    let P := jointUL.map (coherentPostnikovTests X) ≫ spacesValueUniverseLift.{0}
    let v : (jointUL.obj FinitePostnikovTests.{0}) _⦋0⦌ := ULift.up (testVertex Y booleanTruncated)
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget)
      (d : BoundedSplitHypercover.Index (topology X) (⊤_ (Site X)))
      (hd : IsConnectedAffineHypercover X (decode (etaleSplitClass X) d)),
      f ≠ g ∧ Nonempty (decode (etaleSplitClass X) d ⟶ b.obj) ∧
      ∃ (R : jointUL.{0}.obj spaces.{0} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{1})
        (e : Edge (functionSpaceVertexEquiv _ _ P) (colimitConeApex (jointSourceCocone X R k)))
        (H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Y)),
        let Q := jointSourceCocone X R k
        let a := jointCodeVertex X d hd
        IsColimitDiagram Q ∧ IsIso (homMk e) ∧
        (colimitConeLeg (Q ≫ evalAtVertex v spaces.{1}) a).edge =
          (colimitConeLeg (source X Y) (i.app (op ⦋0⦌) a)).edge ∧
        coefficientInterval H = liftedStrictCoefficient boolFlip ≫ R ∧
        liftedTestInterval booleanCoefficientEdge ≫ (functionSpaceVertexEquiv _ _).symm (colimitConeApex Q) =
          SSet.yonedaEquiv.symm (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge := by
  obtain ⟨b, f, g, hfg, _⟩ := movingCechRefinements
  obtain ⟨d, r, hd⟩ := exists_bounded_connectedAffine_refinement movingBase b.obj
  obtain ⟨R, _, e, hc, _, _, _, he, _, hv, hs⟩ := jointTestColimit movingBase
  obtain ⟨H, hH, hi, _⟩ := hs boolFlip booleanTruncated booleanTruncated
  have hb : booleanCoefficientEdge = strictFiniteEdge boolFlip booleanTruncated booleanTruncated :=
    Edge.ext (Subtype.ext booleanCoefficient_edge_val)
  rw [← hb] at hi
  exact ⟨boolFlip_edge_ne_id, b, f, g, d, hd, hfg, ⟨r⟩, R, e, H, hc, he,
    (hv (discreteKan Bool) booleanTruncated).2 (jointCodeVertex movingBase d hd), hH, hi⟩


end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
