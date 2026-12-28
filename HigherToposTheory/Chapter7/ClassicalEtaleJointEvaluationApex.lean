module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointOrdinaryFamily
import all HigherToposTheory.Chapter7.ClassicalEtaleCoherentPostnikovTest
import all HigherToposTheory.Chapter5.PrintedYonedaMapping

/-! The joint cone evaluated at its apex on the entire finite-test diagram. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The evaluation calculation of liftVerdierPathComplex_eval for arbitrary vertices. -/
private theorem liftedExponential_eval {A B : SSet.{u + 1}} (p : A _⦋0⦌) :
    simplicialULiftExpComparison A B ≫ evalAtVertex (ULift.up p : (jointUL.obj A) _⦋0⦌)
      (jointUL.obj B) = jointUL.map (evalAtVertex p B) := by
  rw [comp_evalAtVertex, simplicialULiftExpComparison, uncurry_curry]
  have hv : evalAtVertex p B =
      lift (SSet.const p) (𝟙 ((ihom A).obj B)) ≫ (ihom.ev A).app B := by
    simpa only [Category.id_comp, uncurry_id_eq_ev] using
      (comp_evalAtVertex p (𝟙 ((ihom A).obj B)))
  rw [hv, Functor.map_comp, ← Category.assoc]
  apply congrArg (· ≫ jointUL.map ((ihom.ev A).app B))
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  change (Functor.LaxMonoidal.μ jointUL _ _).app n
    ⟨ULift.up ((SSet.const p).app n a.down), a⟩ = ULift.up ((SSet.const p).app n a.down, a.down)
  exact liftedProduct_apply _ _

variable (X : Scheme.{u})

private abbrev jointApexEval :=
  evalAtVertex (simplicialRightConeVertex (liftedJointIndex X)) spaces.{u + 1}

private abbrev jointTestsInclusion :=
  jointUL.map (finitelyTruncatedObjects spaces.{u}).ι

private theorem jointEvaluationApex :
    jointTestsInclusion.{u} ≫ (liftedEvaluationFamily (topology X) (etaleTerminalChart X) ≫
      jointConePre X) ≫ jointApexEval X =
    jointUL.map (coherentPostnikovTests X) ≫ spacesValueUniverseLift.{u} := by
  let J := topology X
  let x := etaleTerminalChart X
  let T := BoundedMappingIndex J x
  let q := boundedMappingCone J x
  have hv : q.app (op ⦋0⦌) (simplicialRightConeVertex T) = colimitConeApex q :=
    (SSet.yonedaEquiv_comp _ _).symm
  unfold jointApexEval jointConePre jointConeMap liftedEvaluationFamily
  simp only [Category.assoc]
  rw [evalAtVertex_pre, simplicialRightConeVertex_map, ihom_map_comp_evalAtVertex,
    ← Category.assoc ((MonoidalClosed.pre _).app _), evalAtVertex_pre,
    liftedIndConeHomotopy_apex_vertex, ← Category.assoc (simplicialULiftExpComparison _ _),
    liftedExponential_eval, ← jointUL.map_comp_assoc (transposeFamily q), transposeFamily_apply, hv]
  rw [coherentPostnikovTests_eq, Functor.map_comp, Category.assoc]
  rfl

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
