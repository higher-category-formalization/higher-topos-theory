module

import all HigherToposTheory.Chapter7.ClassicalEtaleOrdinaryTestLift

/-! The named ordinary étale shape comparison to the joint truncated-test colimit. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private theorem ordinaryJointColimit :
    let i := jointLiftedInclusion X
    let k := jointTestsInclusion.{u}
    let q := liftedEvaluationFamily (topology X) (etaleTerminalChart X) ≫ jointConePre X
    let A := functionSpaceVertexEquiv _ _ (liftTests (ordinaryEtaleTests X))
    let P := functionSpaceVertexEquiv _ _ (liftTests (coherentPostnikovTests X))
    ∃ (R : jointUL.{u}.obj spaces.{u} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1})
      (t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ R))
      (a : Edge A P) (e : Edge P (colimitConeApex (jointSourceCocone X R k)))
      (c : Edge A (colimitConeApex (jointSourceCocone X R k))),
      let Q := jointSourceCocone X R k
      IsColimitDiagram Q ∧
      colimitConeDiagram Q = i ≫ transposeFamily (k ≫
        literalBoundedMappingClassifier (topology X) (terminalIsTerminal (C := Site X))) ∧
      colimitConeApex Q = functionSpaceVertexEquiv _ _ (jointApexTests X R) ∧
      IsIso (homMk t) ∧ IsIso (homMk e) ∧ e.edge = (jointTestProjection X).app (op ⦋1⦌) t.edge ∧
      homMk a = (liftedOrdinaryToPostnikov X).hom ∧
      homMk c = (liftedOrdinaryToPostnikov X).hom ≫ homMk e ∧
      IsIso (homMk c) ∧ Nonempty (Edge.CompStruct a e c) ∧
      ∀ {Y Z : KanCat.{u}} (f : Y ⟶ Z) (hy : TruncatedTest Y) (hz : TruncatedTest Z),
        ∃ H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Z),
          coefficientInterval H = liftedStrictCoefficient f ≫ R ∧
          liftedTestInterval (strictFiniteEdge f hy hz) ≫ (functionSpaceVertexEquiv _ _).symm (colimitConeApex Q) =
            SSet.yonedaEquiv.symm (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge ∧
          liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
              (classicalRestrictedIso X i Z).hom =
            (classicalRestrictedIso X i Y).hom ≫ spacesπ₀.map (coneCoefficientAtApex H) := by
  obtain ⟨R, t, e, hQ, hb, hv, ht, he, hp, _, hs⟩ := jointTestColimit X
  obtain ⟨a, c, ha, hc, hi, hΔ⟩ := ordinaryTestTriangle X e he
  exact ⟨R, t, a, e, c, hQ, hb, hv, ht, he, hp, ha, hc, hi, hΔ, hs⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
