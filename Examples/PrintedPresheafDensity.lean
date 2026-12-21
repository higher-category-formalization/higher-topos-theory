module

import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter1.SimplicialCones
import all HigherToposTheory.Chapter4.FullSubcategoryComma

/-!
The canonical cone over the target representable of the walking arrow
contains the original nonidentity Yoneda arrow and the identity of its
target. The two source labels are distinct.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension HigherToposTheory.PresheafUniversalProperty
open scoped CategoryTheory.Prod Simplicial

namespace PrintedPresheafDensityExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev L := (SSet.uliftFunctor.{1,0}).obj I
private abbrev edge : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)
private abbrev src : L _⦋0⦌ := ULift.up (I.δ 1 edge)
private abbrev tgt : L _⦋0⦌ := ULift.up (I.δ 0 edge)
private abbrev Y := printedYonedaEmbedding I
private abbrev X : (printedPresheaves I) _⦋0⦌ := Y.app (op ⦋0⦌) tgt

private def liftedArrow : (Δ[1] : SSet.{1}) ⟶ L :=
  SSet.yonedaEquiv.symm (ULift.up edge)

private def originalArrow : (Δ[1] : SSet.{1}) ⟶ printedPresheaves I :=
  liftedArrow ≫ Y

set_option backward.isDefEq.respectTransparency false in
private theorem liftedArrow_face (i : Fin 2) :
    SSet.stdSimplex.δ i ≫ liftedArrow = SSet.const (ULift.up (I.δ i edge)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
  have h : SSet.yonedaEquiv liftedArrow = (ULift.up edge : L _⦋1⦌) :=
    (SSet.yonedaEquiv (X := L) (n := ⦋1⦌)).apply_symm_apply _
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem originalArrow_target : SSet.stdSimplex.δ (0 : Fin 2) ≫ originalArrow =
    (SSet.const X : (Δ[0] : SSet.{1}) ⟶ printedPresheaves I) := by
  rw [originalArrow, ← Category.assoc, liftedArrow_face]
  exact SSet.const_comp _ _

set_option backward.isDefEq.respectTransparency false in
private theorem originalArrow_source : SSet.stdSimplex.δ (1 : Fin 2) ≫ originalArrow =
    (SSet.const (Y.app (op ⦋0⦌) src) : (Δ[0] : SSet.{1}) ⟶ printedPresheaves I) := by
  rw [originalArrow, ← Category.assoc, liftedArrow_face]
  exact SSet.const_comp _ _

private abbrev pointX : (Δ[0] : SSet.{1}) ⟶ printedPresheaves I := SSet.const X

private theorem joinPoints_source :
    simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl

private def sliceArrow (a : (Δ[1] : SSet.{1}) ⟶ printedPresheaves I)
    (ha : SSet.stdSimplex.δ (0 : Fin 2) ≫ a = pointX) :
    (Δ[0] : SSet.{1}) ⟶ simplicialOvercategory pointX :=
  (simplicialOvercategoryHomEquiv pointX Δ[0]).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ a, by rw [← Category.assoc, joinPoints_target, ha]⟩

private def slicePoint (v : L _⦋0⦌) (a : (Δ[1] : SSet.{1}) ⟶ printedPresheaves I)
    (ha : SSet.stdSimplex.δ (0 : Fin 2) ≫ a = pointX)
    (hb : SSet.stdSimplex.δ (1 : Fin 2) ≫ a = SSet.const (Y.app (op ⦋0⦌) v)) :
    (Δ[0] : SSet.{1}) ⟶ printedYonedaDensityIndex I X := by
  refine pullback.lift (sliceArrow a ha) (SSet.const v) ?_
  rw [simplicialOvercategoryProjection_homEquiv, sliceArrow, Equiv.apply_symm_apply, ← Category.assoc,
    joinPoints_source, hb, SSet.const_comp]
private def sourceArrow : (Δ[0] : SSet.{1}) ⟶ printedYonedaDensityIndex I X :=
  slicePoint src originalArrow originalArrow_target originalArrow_source

private def targetIdentity : (Δ[0] : SSet.{1}) ⟶ printedYonedaDensityIndex I X :=
  slicePoint tgt (SSet.const X) (SSet.comp_const _ _) (SSet.comp_const _ _)

private theorem endpoints_distinct : src ≠ tgt := by
  intro h
  have h' := congrArg (fun y : L _⦋0⦌ ↦ SSet.stdSimplex.obj₀Equiv (n := 1) y.down) h
  exact (by decide : (0 : Fin 2) ≠ 1) h'

set_option backward.isDefEq.respectTransparency false in
example :
    sourceArrow ≠ targetIdentity ∧
      simplicialRightConeFunctor.map sourceArrow ≫ printedYonedaDensityCone I X =
        (simplicialJoinStdIso 0 0).hom ≫ originalArrow ∧
      IsColimitDiagram (printedYonedaDensityCone I X) := by
  refine ⟨fun h ↦ endpoints_distinct ?_, ?_, isColimitDiagram_printedYonedaDensityCone I X⟩
  · have he := congrArg (SSet.yonedaEquiv ∘ (· ≫ linkProjection Y (SSet.const X : Δ[0] ⟶ _))) h
    simpa only [Function.comp_apply, sourceArrow, targetIdentity, slicePoint,
      linkProjection, pullback.lift_snd, SSet.yonedaEquiv_const] using he
  · change simplicialJoinBifunctor.map (sourceArrow ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫
      linkEvaluation Y (SSet.const X) = _
    rw [linkEvaluation_on_probe, sourceArrow, slicePoint, pullback.lift_fst]
    rw [sliceArrow, Equiv.apply_symm_apply]


private def identityPresheafDiagram :
    (colimitPreservingFunctors I (printedPresheaves I) : SSet.{1}) _⦋0⦌ := by
  let P := printedPresheaves I
  let x := functionSpaceVertexEquiv P P (𝟙 P)
  refine ⟨x, ?_⟩
  unfold colimitPreservingFunctors
  rw [mem_fullSubcategory_obj_zero]
  change PreservesSmallColimits ((functionSpaceVertexEquiv P P).symm x)
  rw [Equiv.symm_apply_apply]
  intro K inst c hc
  exact (congrArg (fun d : simplicialRightCone K ⟶ P ↦ IsColimitDiagram d) (Category.comp_id c)).mpr hc

/-- At the identity functor the universal restriction recovers the
original Yoneda diagram on the nonidentity arrow of the walking arrow. -/
example :
    liftedArrow ≫
      (functionSpaceVertexEquiv L (printedPresheaves I)).symm
        ((yonedaRestriction I (printedPresheaves I)).app (op ⦋0⦌) identityPresheafDiagram) =
      originalArrow := by
  have h := functionSpaceVertexEquiv_pre Y (𝟙 (printedPresheaves I))
  unfold yonedaRestriction
  change liftedArrow ≫ (functionSpaceVertexEquiv L (printedPresheaves I)).symm
    (((MonoidalClosed.pre Y).app (printedPresheaves I)).app (op ⦋0⦌) identityPresheafDiagram.val) =
    originalArrow
  have hId : identityPresheafDiagram.val = functionSpaceVertexEquiv _ _ (𝟙 (printedPresheaves I)) := by
    unfold identityPresheafDiagram
    rfl
  rw [hId, h, Equiv.symm_apply_apply, Category.comp_id]
  rfl

end
end PrintedPresheafDensityExamples
