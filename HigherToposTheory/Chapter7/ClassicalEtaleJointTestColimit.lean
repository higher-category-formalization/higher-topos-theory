module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointSourceEndpoints

/-! The projected Postnikov edge lands at the actual functor-category colimit. -/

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

private theorem jointTestColimit :
    let i := jointLiftedInclusion X
    let k := jointTestsInclusion.{u}
    let q := liftedEvaluationFamily (topology X) (etaleTerminalChart X) ≫ jointConePre X
    let P := jointUL.map (coherentPostnikovTests X) ≫ spacesValueUniverseLift.{u}
    ∃ (R : jointUL.{u}.obj spaces.{u} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1})
      (t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ R))
      (e : Edge (functionSpaceVertexEquiv _ _ P) (colimitConeApex (jointSourceCocone X R k))),
      let Q := jointSourceCocone X R k
      IsColimitDiagram Q ∧
      colimitConeDiagram Q = i ≫ transposeFamily (k ≫
        literalBoundedMappingClassifier (topology X) (terminalIsTerminal (C := Site X))) ∧
      colimitConeApex Q = functionSpaceVertexEquiv _ _ (jointApexTests X R) ∧
      IsIso (homMk t) ∧ IsIso (homMk e) ∧ e.edge = (jointTestProjection X).app (op ⦋1⦌) t.edge ∧
      (∀ (W : KanCat.{u}) (h : TruncatedTest W), let b : (jointUL.obj FinitePostnikovTests.{u}) _⦋0⦌ := ULift.up (testVertex W h)
        Q ≫ evalAtVertex b spaces.{u + 1} = restrictedCone X i W ∧
        ∀ a : (liftedJointIndex X) _⦋0⦌,
          (colimitConeLeg (Q ≫ evalAtVertex b spaces.{u + 1}) a).edge =
            (colimitConeLeg (source X W) (i.app (op ⦋0⦌) a)).edge) ∧
      ∀ {Y Z : KanCat.{u}} (f : Y ⟶ Z) (hy : TruncatedTest Y) (hz : TruncatedTest Z),
        ∃ H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Z),
          coefficientInterval H = liftedStrictCoefficient f ≫ R ∧
          liftedTestInterval (strictFiniteEdge f hy hz) ≫ (functionSpaceVertexEquiv _ _).symm (colimitConeApex Q) =
            SSet.yonedaEquiv.symm (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge ∧
          liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
              (classicalRestrictedIso X i Z).hom =
            (classicalRestrictedIso X i Y).hom ≫ spacesπ₀.map (coneCoefficientAtApex H) := by
  obtain ⟨R, t, e, ht, he, hp, hb, hv, hs⟩ := jointTestEquivalence X
  let k := jointTestsInclusion.{u}
  have ha : colimitConeApex (jointSourceCocone X R k) =
      functionSpaceVertexEquiv _ _ (jointApexTests X R) := jointSourceCocone_apex X R k
  refine ⟨R, t, e.ofEq rfl ha.symm, jointSourceCocone_isColimit X R k hv,
    jointSourceCocone_base X R k hb, ha, ht, isIso_homMk_of_edge_eq e _ rfl he, hp, ?_, ?_⟩
  · intro W h
    exact ⟨jointSourceCocone_eval X R k (ULift.up (testVertex W h)) W rfl (hv W),
      jointSourceCocone_leg X R k (ULift.up (testVertex W h)) W rfl (hv W)⟩
  · intro Y Z f hy hz
    obtain ⟨H, hH, hE, hπ⟩ := hs f hy hz
    refine ⟨H, hH, ?_, hπ⟩
    rw [ha, Equiv.symm_apply_apply]
    exact hE

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
