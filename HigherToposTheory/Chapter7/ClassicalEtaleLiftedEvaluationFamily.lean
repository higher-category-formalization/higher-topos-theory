module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedConeInterval
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import all HigherToposTheory.Chapter5.IndAmbientCones

/-! The literal lifted evaluation cones over a whole coefficient diagram. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

/-- Evaluate the original bounded mapping cone on the whole coefficient space,
then apply the same join and value lifts as `liftedOriginalEvaluationCone`. -/
private def liftedEvaluationFamily :
    UL.obj spaces.{u} ⟶
      (ihom (simplicialRightCone (UL.obj (BoundedMappingIndex J X)))).obj spaces.{u + 1} :=
  let T := BoundedMappingIndex J X
  UL.map (transposeFamily (boundedMappingCone J X)) ≫
    simplicialULiftExpComparison (simplicialRightCone T) spaces.{u} ≫
    (MonoidalClosed.pre (uliftJoinStdIso.{u + 1, u + 2} T ⦋0⦌).inv).app (UL.obj spaces.{u}) ≫
    (ihom (simplicialRightCone (UL.obj T))).map spacesValueUniverseLift.{u}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The common family recovers the exact original evaluated cone after universe
lift. This holds on every vertex of a supplied coefficient diagram. -/
private theorem liftedEvaluationFamily_vertex (a : spaces.{u} _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm ((liftedEvaluationFamily J X).app (op ⦋0⦌) (ULift.up a)) =
      IndAmbient.liftCone.{u + 1, u + 2} (boundedMappingCone J X ≫ evalAtVertex a spaces.{u}) ≫
        spacesValueUniverseLift.{u} := by
  let T := BoundedMappingIndex J X
  let q := boundedMappingCone J X ≫ evalAtVertex a spaces.{u}
  let F := transposeFamily (boundedMappingCone J X)
  let l := (uliftJoinStdIso.{u + 1, u + 2} T ⦋0⦌).inv
  let p := (MonoidalClosed.pre l).app (UL.obj spaces.{u})
  let r := (ihom (simplicialRightCone (UL.obj T))).map spacesValueUniverseLift.{u}
  have hF : F.app (op ⦋0⦌) a = functionSpaceVertexEquiv _ _ q :=
    (Equiv.symm_apply_eq _).mp ((transposeFamily_apply F a).symm.trans
      (congrArg (· ≫ evalAtVertex a spaces.{u}) (transposeFamily_twice (boundedMappingCone J X))))
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  change r.app (op ⦋0⦌) (p.app (op ⦋0⦌)
    ((simplicialULiftExpComparison (simplicialRightCone T) spaces.{u}).app (op ⦋0⦌)
      (ULift.up (F.app (op ⦋0⦌) a)))) =
    functionSpaceVertexEquiv _ _ ((l ≫ UL.map q) ≫ spacesValueUniverseLift.{u})
  rw [hF, simplicialULiftExpComparison_vertex]
  change r.app (op ⦋0⦌)
      (((MonoidalClosed.pre l).app (UL.obj spaces.{u})).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ (UL.map q))) = _
  rw [functionSpaceVertexEquiv_pre]
  exact functionSpaceVertexEquiv_post _ _

/-- The family on any chosen simplicial diagram of coefficients takes the
specified colimit at each coefficient, with the actual chosen cone. -/
private theorem liftedEvaluationFamily_isColimit_on {B : SSet.{u + 2}}
    (k : B ⟶ UL.obj spaces.{u}) (b : B _⦋0⦌) :
    IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm
      ((k ≫ liftedEvaluationFamily J X).app (op ⦋0⦌) b)) := by
  let a := (k.app (op ⦋0⦌) b).down
  change IsColimitDiagram
    ((functionSpaceVertexEquiv _ _).symm ((liftedEvaluationFamily J X).app (op ⦋0⦌) (ULift.up a)))
  let : FunctorToTypes.Small.{u} (UL.obj (BoundedMappingIndex J X)) := IndAmbient.small_lift _
  exact (liftedEvaluationFamily_vertex J X a).symm ▸
    preservesSmallColimits_spacesValueUniverseLift _
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 (boundedMappingCone_eval J X a))

end

end HigherToposTheory.HoyoisTestSpaceNaturality
