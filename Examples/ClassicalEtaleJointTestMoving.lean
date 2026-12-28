module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointTestEquivalence
import all Examples.ClassicalEtaleJointOrdinaryMoving

/-! The space-valued naturality square on the original Boolean test over Spec ℤ. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem jointTestMappedEdge {X : Scheme.{u}}
    {R : jointUL.{u}.obj spaces.{u} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1}}
    {y z : FinitePostnikovTests.{u} _⦋0⦌} (a : FinitePostnikovTests.{u}.Edge y z)
    {p q : simplicialRightCone (liftedJointIndex X) ⟶ spaces.{u + 1}}
    (H : SSet.Homotopy p q)
    (h : liftedTestInterval a ≫ jointApexTests X R =
      SSet.yonedaEquiv.symm (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge) :
    ((edgeULiftUp a).map (jointApexTests X R)).edge =
      (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge := by
  have ha : SSet.yonedaEquiv (liftedTestInterval a) = (edgeULiftUp.{u + 2} a).edge := by
    rw [liftedTestInterval, SSet.yonedaEquiv_comp]
    change ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm a.edge)) = ULift.up a.edge
    rw [Equiv.apply_symm_apply]
  have he := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, ha, Equiv.apply_symm_apply] at he
  exact he

private theorem movingJointTestSquare :
    let X := movingBase
    let Y := discreteKan Bool
    let i := jointLiftedInclusion X
    let C := restrictedCone X i Y
    let P := jointUL.map (coherentPostnikovTests X) ≫ spacesValueUniverseLift.{0}
    let a := edgeULiftUp.{2} booleanCoefficientEdge
    let v : (jointUL.obj FinitePostnikovTests.{0}) _⦋0⦌ := ULift.up (testVertex Y booleanTruncated)
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (R : jointUL.{0}.obj spaces.{0} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{1})
      (e : Edge (functionSpaceVertexEquiv _ _ P) (functionSpaceVertexEquiv _ _ (jointApexTests X R)))
      (H : SSet.Homotopy C C),
      IsIso (homMk e) ∧ coefficientInterval H = liftedStrictCoefficient boolFlip ≫ R ∧
      (a.map (jointApexTests X R)).edge =
        (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge ∧
      homMk (a.map P) ≫ homMk (functionSpaceEdgeValue e v) =
        homMk (functionSpaceEdgeValue e v) ≫ homMk (a.map (jointApexTests X R)) ∧
      liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map boolFlip))) ≫
          (classicalRestrictedIso X i Y).hom =
        (classicalRestrictedIso X i Y).hom ≫ spacesπ₀.map (coneCoefficientAtApex H) := by
  obtain ⟨R, _, e, _, he, _, _, _, hR⟩ := jointTestEquivalence movingBase
  obtain ⟨H, hH, ha, hπ⟩ := hR boolFlip booleanTruncated booleanTruncated
  have hb : booleanCoefficientEdge = strictFiniteEdge boolFlip booleanTruncated booleanTruncated :=
    Edge.ext (Subtype.ext booleanCoefficient_edge_val)
  rw [← hb] at ha
  exact ⟨movingJointOrdinaryRadial.1, R, e, H, he, hH, jointTestMappedEdge booleanCoefficientEdge H ha,
    functionSpaceEdgeValue_naturality e (edgeULiftUp booleanCoefficientEdge), hπ⟩


end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
