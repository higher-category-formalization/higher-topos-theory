module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointTestEquivalence

/-! Recover the literal mapped test edge from its lifted interval. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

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

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
