module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointTestEquivalence
import HigherToposTheory.Chapter5.ColimitPreservingFunctorPresentability

/-! The original joint source is a colimit in the coefficient functor category. -/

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

private abbrev jointSourceCocone :
    simplicialRightCone (liftedJointIndex X) ⟶ (ihom B).obj spaces.{u + 1} :=
  transposeFamily (k ≫ R)

private theorem jointSourceCocone_eval (b : B _⦋0⦌) (W : KanCat.{u})
    (hb : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W))
    (hv : (functionSpaceVertexEquiv _ _).symm (R.app (op ⦋0⦌) (ULift.up (spaces.ofKan W))) =
      restrictedCone X (jointLiftedInclusion X) W) :
    jointSourceCocone X R k ≫ evalAtVertex b spaces.{u + 1} =
      restrictedCone X (jointLiftedInclusion X) W := by
  rw [jointSourceCocone, transposeFamily_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, hb, hv]

private theorem jointSourceCocone_isColimit [IsLocallyNoetherian X]
    (hv : ∀ W : KanCat.{u}, (functionSpaceVertexEquiv _ _).symm
      (R.app (op ⦋0⦌) (ULift.up (spaces.ofKan W))) = restrictedCone X (jointLiftedInclusion X) W) :
    IsColimitDiagram (jointSourceCocone X R k) := by
  let : FunctorToTypes.Small.{u + 1} (liftedJointIndex X) :=
    fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective
  apply (ColimitPreservingFunctorPresentability.isColimitDiagram_functorCategory_iff
    admitsSmallColimits_spaces (jointSourceCocone X R k)).2
  intro b
  let W := spaces.vertexEquiv (k.app (op ⦋0⦌) b).down
  have hb : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan W) :=
    (congrArg ULift.up (spaces.vertexEquiv.symm_apply_apply _)).symm
  rw [jointSourceCocone_eval X R k b W hb (hv W)]
  exact (isColimitDiagram_restrict_iff (jointLiftedInclusion_cofinal X) (source X W)).1
    (boundedSourceCone_isColimit W)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
