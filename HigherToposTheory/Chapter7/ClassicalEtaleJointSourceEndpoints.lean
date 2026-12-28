module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointSourceColimit

/-! The original classifier, apex and radial simplices of the transposed joint cone. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{u})
    (R : jointUL.{u}.obj spaces.{u} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{u + 1})
    {B : SSet.{u + 2}} (k : B ⟶ jointUL.{u}.obj spaces.{u})

private theorem jointSourceCocone_base
    (hb : R ≫ coneProjection (liftedJointIndex X) =
      literalBoundedMappingClassifier (topology X) (terminalIsTerminal (C := Site X)) ≫ jointBasePre X) :
    colimitConeDiagram (jointSourceCocone X R k) = jointLiftedInclusion X ≫
      transposeFamily (k ≫ literalBoundedMappingClassifier (topology X) (terminalIsTerminal (C := Site X))) := by
  change simplicialRightConeDiagram.app _ ≫ transposeFamily (k ≫ R) = _
  apply_fun transposeFamily using (Function.LeftInverse.injective (fun f ↦ transposeFamily_twice f))
  rw [transposeFamily_pre, transposeFamily_twice, transposeFamily_pre, transposeFamily_twice,
    Category.assoc, hb, Category.assoc]

private theorem jointSourceCocone_apex :
    colimitConeApex (jointSourceCocone X R k) =
      functionSpaceVertexEquiv _ _ (k ≫ R ≫ jointApexEval X) := by
  let Q := jointSourceCocone X R k
  have hv : Q.app (op ⦋0⦌) (simplicialRightConeVertex (liftedJointIndex X)) =
      colimitConeApex Q := (SSet.yonedaEquiv_comp _ _).symm
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, ← hv, ← transposeFamily_apply]
  unfold Q jointSourceCocone
  rw [transposeFamily_twice, Category.assoc]

private theorem jointSourceCocone_leg (b : B _⦋0⦌) (W : KanCat.{u})
    (hb : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W))
    (hv : (functionSpaceVertexEquiv _ _).symm (R.app (op ⦋0⦌) (ULift.up (spaces.ofKan W))) =
      restrictedCone X (jointLiftedInclusion X) W)
    (a : (liftedJointIndex X) _⦋0⦌) :
    (colimitConeLeg (jointSourceCocone X R k ≫ evalAtVertex b spaces.{u + 1}) a).edge =
      (colimitConeLeg (source X W) ((jointLiftedInclusion X).app (op ⦋0⦌) a)).edge := by
  rw [jointSourceCocone_eval X R k b W hb hv]
  exact jointCone_leg X (source X W) a

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
