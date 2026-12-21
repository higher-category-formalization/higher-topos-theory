module

import HigherToposTheory.Chapter5.IdempotentCompletionKanExtension
import all Examples.IdempotentCompleteSlices
import all Examples.IdempotentCompletionCofinality

/-!
The identity functor of the walking retract extends its restriction to the
proper full subcategory on `X`. At the omitted vertex `Y`, its original
comma cone contains the leg `r : X ⟶ Y`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.WalkingRetract HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.FullInclusionKanExtension (identityLeftExtension)
open HigherToposTheory.Examples (idemPlus_extend)
open IdempotentCompletionCofinalityExample (P retractDense)
open scoped Simplicial CategoryTheory.Prod

namespace IdempotentCompletionKanExtensionExample

private abbrev inclusion := (fullSubcategory IdemPlus.{0} P).ι
private abbrev x : IdemPlus.{0} _⦋0⦌ := nerveVertex X
private abbrev y : IdemPlus.{0} _⦋0⦌ := nerveVertex Y
private abbrev σ : (Δ[0] : SSet.{0}) ⟶ IdemPlus.{0} := SSet.yonedaEquiv.symm y

private noncomputable def edge : (Δ[1] : SSet.{0}) ⟶ IdemPlus.{0} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ r)

private theorem edge_yoneda : SSet.yonedaEquiv edge = ComposableArrows.mk₁ r :=
  Equiv.apply_symm_apply _ _

private noncomputable def leg : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ IdemPlus.{0} :=
  (simplicialJoinStdIso 0 0).hom ≫ edge

private theorem leg_base : simplicialJoinInl Δ[0] Δ[0] ≫ leg = SSet.const x := by
  rw [leg, ← Category.assoc, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality, edge_yoneda, SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

private theorem leg_apex : simplicialJoinInr Δ[0] Δ[0] ≫ leg = σ := by
  rw [leg, ← Category.assoc, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality, edge_yoneda, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

private noncomputable def commaVertex : (Δ[0] : SSet.{0}) ⟶ commaLink P y := by
  let x₀ : (fullSubcategory IdemPlus.{0} P : SSet.{0}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero P _).2 rfl⟩
  let e := simplicialOvercategoryHomEquiv σ (Δ[0] : SSet.{0})
  refine pullback.lift (e.symm ⟨leg, leg_apex⟩) (SSet.const x₀) ?_
  rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, leg_base,
    SSet.const_comp]
  rfl

example : y ∉ Set.range (inclusion.app (op ⦋0⦌)) ∧
    (identityLeftExtension P (𝟙 IdemPlus.{0})).IsLeftKan ∧
    IsColimitDiagram (inducedCommaCone P (𝟙 IdemPlus.{0}) y) ∧
    simplicialJoinInl (commaLink P y) Δ[0] ≫ inducedCommaCone P (𝟙 IdemPlus.{0}) y =
      linkProjection inclusion σ ≫ (inclusion ≫ 𝟙 IdemPlus.{0}) ∧
    simplicialJoinInr (commaLink P y) Δ[0] ≫ inducedCommaCone P (𝟙 IdemPlus.{0}) y = σ ∧
    simplicialJoinBifunctor.map (commaVertex ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
      inducedCommaCone P (𝟙 IdemPlus.{0}) y = leg := by
  refine ⟨?_, isLeftKanExtension_of_idempotentCompletion P _ idemPlus_extend retractDense,
    isPointwiseLeftKan_of_idempotentCompletion P _ idemPlus_extend retractDense y, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have hx := (mem_fullSubcategory_obj_zero P _).1 a.property
    have h : y = x := ha.symm.trans (congrArg HomotopyCategory.objEquiv hx)
    exact X_ne_Y (congrArg nerveEquiv h).symm
  · exact linkEvaluation_inl_assoc inclusion σ _
  · rw [inducedCommaCone, linkEvaluation_inr_assoc, Category.comp_id]
  · rw [inducedCommaCone, Category.comp_id, linkEvaluation_on_probe, commaVertex,
      pullback.lift_fst, Equiv.apply_symm_apply]

end IdempotentCompletionKanExtensionExample
