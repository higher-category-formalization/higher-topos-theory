module

import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedEvaluationFamily
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams

/-! The strict coefficient intervals of the whole lifted evaluation family. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open BraidedCategory
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev liftedStrictCoefficient {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (Δ[1] : SSet.{u + 2}) ⟶ UL.obj spaces.{u} :=
  (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ UL.map (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge)

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

set_option maxHeartbeats 900000 in
/-- The whole evaluation family restricts to the very same original evaluated
cylinder used by the charted interval comparison. -/
private theorem liftedEvaluationFamily_strictCoefficient {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    liftedStrictCoefficient f ≫ liftedEvaluationFamily J X =
      liftedCoefficientInterval J (X := X) f := by
  let T := BoundedMappingIndex J X
  let A := simplicialRightCone T
  let V := spaces.{u}
  let v := spacesValueUniverseLift.{u}
  let F := transposeFamily (boundedMappingCone J X)
  let U := simplicialULiftExpComparison.{u + 1, u + 2} A V
  let l := (uliftJoinStdIso.{u + 1, u + 2} T ⦋0⦌).inv
  let P := (MonoidalClosed.pre l).app (UL.obj V)
  let M := (ihom (simplicialRightCone (UL.obj T))).map v
  let e := SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge
  let j := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
  let H := originalEvaluationHomotopy J X f
  have hH : (A ◁ e) ≫ uncurry F = H.h := by
    change (A ◁ e) ≫ uncurry (transposeFamily (boundedMappingCone J X)) =
      (boundedMappingCone J X ▷ _) ≫ (β_ _ _).hom ≫ (e ▷ _) ≫ (ihom.ev V).app V
    unfold transposeFamily
    rw [uncurry_curry]
    rw [braiding_naturality_left_assoc, whisker_exchange_assoc,
      ← braiding_naturality_right_assoc, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]
  have hLift : (UL.obj A ◁ j) ≫ Functor.LaxMonoidal.μ UL A (Δ[1] : SSet.{u + 1}) =
      (liftedCylinderIso A).inv := by
    let m := Functor.LaxMonoidal.μ UL A (Δ[1] : SSet.{u + 1})
    have hf : inv m ≫ fst _ _ = UL.map (fst A (Δ[1] : SSet.{u + 1})) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    have hs : inv m ≫ snd _ _ = UL.map (snd A (Δ[1] : SSet.{u + 1})) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    change (UL.obj A ◁ j) ≫ m = _
    apply (cancel_mono (inv m)).1
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hf]
      rfl
    · rw [Category.assoc, hs]
      rfl
  apply uncurry_injective
  change uncurry ((((j ≫ UL.map e) ≫ UL.map F ≫ U) ≫ P) ≫ M) =
    uncurry (SSet.yonedaEquiv.symm (natTransEdge (liftedIndConeHomotopy H)).edge)
  change uncurry ((((j ≫ UL.map e) ≫ UL.map F ≫ U) ≫ P) ≫ M) =
    uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (liftedIndConeHomotopy H).h)))
  rw [Equiv.symm_apply_apply, uncurry_curry, uncurry_natural_right, uncurry_pre_app,
    uncurry_natural_left, uncurry_map_simplicialULiftExpComparison]
  simp only [whiskerLeft_comp, Category.assoc]
  change (l ▷ (Δ[1] : SSet.{u + 2})) ≫ (UL.obj A ◁ j) ≫ (UL.obj A ◁ UL.map e) ≫
      Functor.LaxMonoidal.μ UL A V ≫ UL.map (uncurry F) ≫ v =
    (l ▷ (Δ[1] : SSet.{u + 2})) ≫ (liftedCylinderIso A).inv ≫ UL.map H.h ≫ v
  rw [Functor.LaxMonoidal.μ_natural_right_assoc UL A e, ← Functor.map_comp_assoc, hH]
  simpa only [Category.assoc] using
    congrArg (fun m ↦ (l ▷ (Δ[1] : SSet.{u + 2})) ≫ m ≫ UL.map H.h ≫ v) hLift

end

end HigherToposTheory.HoyoisTestSpaceNaturality
