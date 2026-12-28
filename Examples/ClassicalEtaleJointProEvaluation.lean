module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointProEvaluation
import all Examples.ClassicalEtaleJointTestMoving

/-! Boolean negation on the original classical insertion over Spec ℤ. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open EtaleSchemeComponents in
private theorem movingProJointInsertion :
    let Y : finiteKanTests.{0}.FullSubcategory := ⟨discreteKan Bool, booleanTruncated⟩
    let f : Y ⟶ Y := finiteKanTests.homMk boolFlip
    let j := op ((classicalClass movingBase).obj movingClassicalStage)
    let r := classicalProRadial movingBase Y.obj j ≫ (classicalProJointIso movingBase).hom.app Y
    (spacesEdgeOfHom f.hom).edge ≠ (spacesEdgeOfHom (𝟙 Y.obj)).edge ∧
      liftTestTypes.map ((actualClassicalTestMap movingBase (kanTestToHomotopy.map f.hom)).app j) ≫ r =
        r ≫ jointStrictMap movingBase f := by
  let Y : finiteKanTests.{0}.FullSubcategory := ⟨discreteKan Bool, booleanTruncated⟩
  let f : Y ⟶ Y := finiteKanTests.homMk boolFlip
  refine ⟨movingJointTestSquare.1, ?_⟩
  dsimp only
  rw [← Category.assoc, classicalProRadial_testMap, Category.assoc, Category.assoc]
  exact congrArg (classicalProRadial movingBase Y.obj _ ≫ ·)
    ((classicalProJointIso movingBase).hom.naturality f)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
