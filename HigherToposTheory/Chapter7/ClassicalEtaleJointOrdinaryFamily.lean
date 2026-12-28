module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointClassicalRadial
import all HigherToposTheory.Chapter7.ClassicalEtaleJointCoefficientComparison
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison

/-! A single comparison on all coefficients reads back the actual classical action. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality HoyoisFullDHI SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private theorem jointOrdinaryFamily :
    let i := jointLiftedInclusion X
    let q := liftedEvaluationFamily (topology X) (etaleTerminalChart X) ≫ jointConePre X
    ∃ R : jointUL.{u}.obj spaces.{u} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1},
      (∃ t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ R), IsIso (homMk t)) ∧
      R ≫ coneProjection (liftedJointIndex X) =
        literalBoundedMappingClassifier (topology X) (terminalIsTerminal (C := Site X)) ≫ jointBasePre X ∧
      ∀ {Y Z : KanCat.{u}} (f : Y ⟶ Z),
        ∃ H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Z),
          coefficientInterval H = liftedStrictCoefficient f ≫ R ∧
          liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
              (classicalRestrictedIso X i Z).hom =
            (classicalRestrictedIso X i Y).hom ≫ spacesπ₀.map (coneCoefficientAtApex H) := by
  let S := fixedGlobalSectionsSiteData (topology X)
  have hm := exists_jointCoefficientConeComparison X S.I S.hIcof S.hIw S.dI (𝟙 _)
  simp only [Category.id_comp] at hm
  obtain ⟨R, hr, hv, _, t, ht, _⟩ := hm
  refine ⟨R, ⟨t, ht⟩, hr, ?_⟩
  intro Y Z f
  let : (boundedConnectedAffineIndex X : SSet.{u + 1}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory (boundedConnectedAffineStage X)
  let : (liftedJointIndex X).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  apply jointClassicalInterval X (jointLiftedInclusion X) (jointLiftedInclusion_cofinal X)
    (jointConePre_projection X) f (liftedStrictCoefficient f ≫ R)
  · rw [Category.assoc (liftedStrictCoefficient f), hr, Category.assoc (liftedStrictCoefficient f)]
  · intro b W h
    exact (hv ((liftedStrictCoefficient f).app (op ⦋0⦌) b) W h).2

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
