module

import all HigherToposTheory.Chapter7.ClassicalEtaleOrdinaryTestLift
import all HigherToposTheory.Chapter7.ClassicalEtaleJointProColimit
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedApexNaturality

/-! The projected edge belonging to the source fixed by the classical pro-object. -/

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

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private abbrev fixedPostnikovEdge :
    Edge (functionSpaceVertexEquiv _ _ (liftTests (coherentPostnikovTests X)))
      (functionSpaceVertexEquiv _ _ (proTestApex X)) :=
  (jointTestEquivalence X).choose_spec.choose_spec.choose.ofEq rfl
    (congrArg (functionSpaceVertexEquiv _ _) (proTestApex_eq X).symm)

private theorem fixedPostnikovEdge_projected :
    IsIso (homMk (fixedPostnikovEdge X)) ∧
    (fixedPostnikovEdge X).edge = (jointTestProjection X).app (op ⦋1⦌)
      (jointTestEquivalence X).choose_spec.choose.edge := by
  have h := (jointTestEquivalence X).choose_spec.choose_spec.choose_spec
  exact ⟨isIso_homMk_of_edge_eq (jointTestEquivalence X).choose_spec.choose_spec.choose
    _ rfl h.2.1, h.2.2.1⟩

private def fixedPostnikovIso :
    functorHomotopyObj (liftTests (coherentPostnikovTests X)) ≅ functorHomotopyObj (proTestApex X) :=
  letI := (fixedPostnikovEdge_projected X).1
  asIso (homMk (fixedPostnikovEdge X))

private def fixedOrdinaryIso :
    functorHomotopyObj (liftTests (ordinaryEtaleTests X)) ≅ functorHomotopyObj (proTestApex X) :=
  liftedOrdinaryToPostnikov X ≪≫ fixedPostnikovIso X

private theorem fixedOrdinaryTriangle :
    let A := functionSpaceVertexEquiv _ _ (liftTests (ordinaryEtaleTests X))
    let P := functionSpaceVertexEquiv _ _ (liftTests (coherentPostnikovTests X))
    IsColimitDiagram (proTestCocone X) ∧
    ∃ (a : Edge A P) (c : Edge A (functionSpaceVertexEquiv _ _ (proTestApex X))),
      homMk a = (liftedOrdinaryToPostnikov X).hom ∧ homMk c = (fixedOrdinaryIso X).hom ∧
      Nonempty (Edge.CompStruct a (fixedPostnikovEdge X) c) := by
  obtain ⟨a, c, ha, hc, _, h⟩ :=
    ordinaryTestTriangle X (fixedPostnikovEdge X) (fixedPostnikovEdge_projected X).1
  exact ⟨proTestCocone_isColimit X, a, c, ha, hc, h⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
