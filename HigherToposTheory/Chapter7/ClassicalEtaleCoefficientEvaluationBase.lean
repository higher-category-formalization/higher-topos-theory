module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientBaseComparison
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedEvaluationFamilyEdge

/-! Exact readback of the evaluated endpoint on the original lifted cone base. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

set_option maxHeartbeats 850000 in
private theorem liftedEvaluationFamily_base :
    uncurry (liftedEvaluationFamily J X ≫
      (MonoidalClosed.pre (simplicialRightConeDiagram.app (UL.obj (BoundedMappingIndex J X)))).app spaces.{u + 1}) =
    Functor.LaxMonoidal.μ UL (BoundedMappingIndex J X) spaces.{u} ≫ evaluatedBoundedMappingFamily J (X := X) := by
  let T := BoundedMappingIndex J X
  let A := simplicialRightCone T
  let V := spaces.{u}
  let F := transposeFamily (boundedMappingCone J X)
  let j : T ⟶ A := simplicialRightConeDiagram.app T
  let j' : UL.obj T ⟶ simplicialRightCone (UL.obj T) := simplicialRightConeDiagram.app _
  let l := (uliftJoinStdIso.{u + 1, u + 2} T ⦋0⦌).inv
  let v := spacesValueUniverseLift.{u}
  have hl : j' ≫ l = UL.map j := by
    apply (cancel_mono (uliftJoinStdIso.{u + 1, u + 2} T ⦋0⦌).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (uliftJoinStdIso_inl.{u + 1, u + 2} T ⦋0⦌).symm
  let U := simplicialULiftExpComparison.{u + 1, u + 2} A V
  let P := (MonoidalClosed.pre l).app (UL.obj V)
  let M := (ihom (simplicialRightCone (UL.obj T))).map v
  change uncurry ((((UL.map F ≫ U) ≫ P) ≫ M) ≫
      (MonoidalClosed.pre j').app spaces.{u + 1}) =
    Functor.LaxMonoidal.μ UL T V ≫ UL.map (uncurry (boundedMappingDiagram J X)) ≫ v
  rw [uncurry_pre_app, uncurry_natural_right, uncurry_pre_app,
    uncurry_map_simplicialULiftExpComparison]
  simp only [← Category.assoc, ← comp_whiskerRight, hl]
  rw [Functor.LaxMonoidal.μ_natural_left UL j V]
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  rw [← uncurry_pre_app, ← transposeFamily_pre, boundedMappingCone_base]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality
