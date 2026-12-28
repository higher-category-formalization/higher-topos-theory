module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointEvaluationApex

/-! Project the given joint equivalence and read its literal source simplices. -/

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

variable (X : Scheme.{u})

private abbrev jointApexTests (R : jointUL.{u}.obj spaces.{u} ⟶
    (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1}) :=
  jointTestsInclusion.{u} ≫ R ≫ jointApexEval X

private abbrev jointTestProjection :=
  (ihom (jointUL.{u}.obj spaces.{u})).map (jointApexEval X) ≫
    (MonoidalClosed.pre jointTestsInclusion.{u}).app spaces.{u + 1}

private theorem projectJointTestEdge
    {R : jointUL.{u}.obj spaces.{u} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1}}
    (t : Edge (functionSpaceVertexEquiv _ _ (liftedEvaluationFamily (topology X)
      (etaleTerminalChart X) ≫ jointConePre X)) (functionSpaceVertexEquiv _ _ R))
    (ht : IsIso (homMk t)) :
    ∃ e : Edge (functionSpaceVertexEquiv _ _ (jointUL.map (coherentPostnikovTests X) ≫
        spacesValueUniverseLift.{u})) (functionSpaceVertexEquiv _ _ (jointApexTests X R)),
      IsIso (homMk e) ∧ e.edge = (jointTestProjection X).app (op ⦋1⦌) t.edge := by
  let P := jointTestProjection X
  let s := t.map P
  have hs : IsIso (homMk s) := by
    rw [show homMk s = (mapHomotopyCategory P).map (homMk t) from
      (mapHomotopyCategory_map_homMk _ _).symm]
    exact (mapHomotopyCategory P).map_isIso _
  have hv (F : jointUL.{u}.obj spaces.{u} ⟶
      (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1}) :
      P.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F) = functionSpaceVertexEquiv _ _ (jointApexTests X F) := by
    unfold P jointTestProjection
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_pre]
  refine ⟨s.ofEq ((hv _).trans (congrArg (functionSpaceVertexEquiv _ _) (jointEvaluationApex X)))
    (hv R), isIso_homMk_of_edge_eq s _ rfl hs, rfl⟩

private abbrev liftedTestInterval {y z : FinitePostnikovTests.{u} _⦋0⦌}
    (e : FinitePostnikovTests.{u}.Edge y z) :=
  (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ jointUL.map (SSet.yonedaEquiv.symm e.edge)

private theorem jointApexTests_strict {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z)
    (e : FinitePostnikovTests.{u}.Edge (testVertex Y hy) (testVertex Z hz))
    (he : e.map (finitelyTruncatedObjects spaces.{u}).ι = spacesEdgeOfHom f)
    (R : jointUL.{u}.obj spaces.{u} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1})
    (H : SSet.Homotopy (restrictedCone X (jointLiftedInclusion X) Y) (restrictedCone X (jointLiftedInclusion X) Z))
    (hH : coefficientInterval H = liftedStrictCoefficient f ≫ R) :
    liftedTestInterval e ≫ jointApexTests X R =
      SSet.yonedaEquiv.symm (homEdge H (simplicialRightConeVertex (liftedJointIndex X))).edge := by
  have hi : liftedTestInterval e ≫ jointTestsInclusion.{u} = liftedStrictCoefficient f := by
    unfold liftedTestInterval jointTestsInclusion
    rw [Category.assoc, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun a ↦ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      jointUL.map (SSet.yonedaEquiv.symm a)) (congrArg Edge.edge he)
  unfold jointApexTests
  rw [← Category.assoc, hi, ← Category.assoc, ← hH, homEdge_yoneda]
  change curry H.h ≫ evalAtVertex (simplicialRightConeVertex (liftedJointIndex X)) spaces.{u + 1} = _
  rw [comp_evalAtVertex, uncurry_curry]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
