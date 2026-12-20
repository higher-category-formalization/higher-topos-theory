module

import HigherToposTheory.Chapter4.StrongRetractionRightKan

/-!
# The legs of the relative undercategory cones

The walking retract has the section from Y to X and the nonidentity
idempotent at X. Each arrow determines an actual vertex of the relative
undercategory, and the left cone evaluates to that arrow.
-/

open CategoryTheory Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples

open WalkingRetract
open LeanFormalizations.Quasicategories (WalkingIdempotent)

private noncomputable def edge {v : WalkingRetract} (f : v ⟶ X) :
    (Δ[1] : SSet.{0}) ⟶ nerve WalkingRetract :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)

private theorem edge_yoneda {v : WalkingRetract} (f : v ⟶ X) :
    SSet.yonedaEquiv (edge f) = ComposableArrows.mk₁ f :=
  SSet.yonedaEquiv.apply_symm_apply _

private noncomputable def leg {v : WalkingRetract} (f : v ⟶ X) :
    simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ IdemPlus.{0} :=
  (simplicialJoinStdIso 0 0).hom ≫ edge f

private theorem leg_inl {v : WalkingRetract} (f : v ⟶ X) :
    simplicialJoinInl Δ[0] Δ[0] ≫ leg f = nervePoint v := by
  rw [leg, ← Category.assoc, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (X := nerve WalkingRetract) _ = _
  rw [← SSet.yonedaEquiv_naturality, edge_yoneda]
  exact ComposableArrows.ext₀ rfl

private theorem leg_inr {v : WalkingRetract} (f : v ⟶ X) :
    simplicialJoinInr Δ[0] Δ[0] ≫ leg f = nervePoint X := by
  rw [leg, ← Category.assoc, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (X := nerve WalkingRetract) _ = _
  rw [← SSet.yonedaEquiv_naturality, edge_yoneda]
  exact ComposableArrows.ext₀ rfl

private noncomputable def legVertex {v : WalkingRetract} (f : v ⟶ X) :
    (Δ[0] : SSet.{0}) ⟶ strongRetractionUnderSlice.{0} v := by
  let a : WalkingIdempotent.{0} := SingleObj.star _
  let l := (simplicialUndercategoryHomEquiv (nervePoint v) Δ[0]).symm
    ⟨leg f, leg_inl f⟩
  refine pullback.lift (nervePoint a) l ?_
  rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, leg_inr]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact ComposableArrows.ext₀ rfl

private theorem legVertex_evaluation {v : WalkingRetract} (f : v ⟶ X) :
    SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ legVertex f) ≫
        strongRetractionUnderSliceCone v) = ComposableArrows.mk₁ f := by
  change SSet.yonedaEquiv (X := nerve WalkingRetract) _ = _
  rw [strongRetractionUnderSliceCone, ← simplicialUndercategoryHomEquiv_naturality,
    legVertex, pullback.lift_snd, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    (simplicialJoinStdIso 0 0).hom ≫ edge f) = _
  rw [Iso.inv_hom_id_assoc, edge_yoneda]

example : Y ≠ X ∧ e.{0} ≠ 𝟙 X ∧
    SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ legVertex i.{0}) ≫
        strongRetractionUnderSliceCone Y) = ComposableArrows.mk₁ i.{0} ∧
    SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ legVertex e.{0}) ≫
        strongRetractionUnderSliceCone X) = ComposableArrows.mk₁ e.{0} ∧
    idemPlusOppositeIso.{0}.hom.app (op ⦋1⦌)
      (SSet.opObjEquiv.symm (ComposableArrows.mk₁ i.{0})) = ComposableArrows.mk₁ r.{0} ∧
    IsLimitDiagram (strongRetractionUnderSliceCone Y ≫ 𝟙 IdemPlus.{0}) ∧
    IsLimitDiagram (strongRetractionUnderSliceCone X ≫ 𝟙 IdemPlus.{0}) :=
  ⟨X_ne_Y.symm, e_ne_id, legVertex_evaluation _, legVertex_evaluation _,
    idemPlusOppositeIso_section, strongRetraction_isRightKanExtension _ Y,
    strongRetraction_isRightKanExtension _ X⟩

end HigherToposTheory.Examples
