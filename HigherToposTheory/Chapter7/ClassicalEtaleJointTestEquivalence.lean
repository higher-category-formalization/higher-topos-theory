module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointTestProjection
import all HigherToposTheory.Chapter6.GeometricMorphismCategories

/-! The joint apex equivalence on all truncated coefficients and its original strict intervals. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev strictFiniteEdge {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z) :
    FinitePostnikovTests.{u}.Edge (testVertex Y hy) (testVertex Z hz) :=
  (fullSubcategoryEdgeEquiv _ (testVertex Y hy) (testVertex Z hz)).symm (spacesEdgeOfHom f)

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private theorem jointTestEquivalence :
    let i := jointLiftedInclusion X
    let q := liftedEvaluationFamily (topology X) (etaleTerminalChart X) ≫ jointConePre X
    ∃ (R : jointUL.{u}.obj spaces.{u} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1})
      (t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ R))
      (e : Edge (functionSpaceVertexEquiv _ _ (jointUL.map (coherentPostnikovTests X) ≫ spacesValueUniverseLift.{u}))
        (functionSpaceVertexEquiv _ _ (jointApexTests X R))),
      IsIso (homMk t) ∧ IsIso (homMk e) ∧ e.edge = (jointTestProjection X).app (op ⦋1⦌) t.edge ∧
      R ≫ coneProjection (liftedJointIndex X) =
        literalBoundedMappingClassifier (topology X) (terminalIsTerminal (C := Site X)) ≫ jointBasePre X ∧
      (∀ W : KanCat.{u}, (functionSpaceVertexEquiv _ _).symm
        (R.app (op ⦋0⦌) (ULift.up (spaces.ofKan W))) = restrictedCone X i W) ∧
      ∀ {Y Z : KanCat.{u}} (f : Y ⟶ Z) (hy : TruncatedTest Y) (hz : TruncatedTest Z),
        ∃ H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Z),
          coefficientInterval H = liftedStrictCoefficient f ≫ R ∧
          liftedTestInterval (strictFiniteEdge f hy hz) ≫ jointApexTests X R =
            SSet.yonedaEquiv.symm (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge ∧
          liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
              (classicalRestrictedIso X i Z).hom =
            (classicalRestrictedIso X i Y).hom ≫ spacesπ₀.map (coneCoefficientAtApex H) := by
  obtain ⟨R, ⟨t, ht⟩, hbase, hR⟩ := jointOrdinaryFamily X
  obtain ⟨e, he, hp⟩ := projectJointTestEdge X t ht
  refine ⟨R, t, e, ht, he, hp, hbase, ?_, ?_⟩
  · intro W
    obtain ⟨H, hH, _⟩ := hR (𝟙 W)
    have hv := coefficientInterval_vertex H 0
    rw [hH, NatTrans.comp_app, ConcreteCategory.comp_apply, liftedStrictCoefficient_end] at hv
    exact hv
  · intro Y Z f hy hz
    obtain ⟨H, hH, hπ⟩ := hR f
    exact ⟨H, hH, jointApexTests_strict X f hy hz (strictFiniteEdge f hy hz)
      (Edge.ext rfl) R H hH, hπ⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
