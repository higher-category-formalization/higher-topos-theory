module

import all HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback
import all Examples.WeakExponentialEndReadback

/-!
The two diagrams move along `0 ⟶ 1` and `1 ⟶ 2`. Restricting their
original end section to the strict fiber containing the moving index
arrow reads the actual arrow `0 ⟶ 2` in the target twisted-arrow fiber.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial
open AugmentedSimplexCategory

noncomputable section

private def movingBase : (Δ[0] : SSet.{2}) ⟶ K ⨯ K.op :=
  SSet.const (Y := twistedArrow K) movingArrow ≫ twistedArrowProjection K

private def movingLift : (Δ[0] : SSet.{2}) ⟶ pullback (twistedArrowProjection K) movingBase :=
  pullback.lift (SSet.const (Y := twistedArrow K) movingArrow) (𝟙 _) (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
example :
    (originalEndSectionFiber
        (diagramEdgeRightTransformation transformation ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1))
        movingBase ≫
      pullback.fst (twistedArrowProjection C) (movingBase ≫ endBaseMap (endpoint 0) (endpoint 1))).app
        (op ⦋0⦌) (SSet.yonedaEquiv movingLift) = expected 0 2 (by decide) := by
  rw [originalEndSectionFiber_edgeAt, ← SSet.yonedaEquiv_comp]
  have h : movingLift ≫ pullback.fst (twistedArrowProjection K) movingBase =
      SSet.const (Y := twistedArrow K) movingArrow := pullback.lift_fst _ _ _
  rw [h, SSet.yonedaEquiv_const]
  have he : diagramEdgeRightTransformation transformation ≫
      rightTransformationsToEnd (endpoint 0) (endpoint 1) = endPoint := by
    unfold diagramEdgeRightTransformation endPoint rightPoint
    rfl
  rw [he, endPoint_edge]
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl


set_option backward.isDefEq.respectTransparency false in
private theorem mono_movingTargetProjection : Mono (twistedArrowProjection C) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨d⟩
  apply (mono_iff_injective _).2
  intro a b h
  have hS := congrArg ((prod.fst : C ⨯ C.op ⟶ C).app (op d)) h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    twistedArrowProjection_fst, twistedArrowSource_app, twistedArrowSource_app] at hS
  have hT := congrArg ((prod.snd : C ⨯ C.op ⟶ C.op).app (op d)) h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    twistedArrowProjection_snd] at hT
  have hT := congrArg SSet.opObjEquiv hT
  rw [twistedArrowTarget_app, twistedArrowTarget_app] at hT
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  by_cases hi : i.val < d.len + 1
  · let j : Fin (d.len + 1) := ⟨i.val, hi⟩
    have hji : (inl' d d).toOrderHom j = i := by
      apply Fin.ext
      rw [inl'_eval]
      rfl
    have hp := congrArg (fun z : C.obj (op d) ↦ z.obj j) hS
    change a.obj ((inl' d d).toOrderHom j) = b.obj ((inl' d d).toOrderHom j) at hp
    simpa only [hji] using hp
  · let j : Fin (d.len + 1) := ⟨i.val - (d.len + 1), by
        have hb := i.isLt
        change i.val < d.len + d.len + 1 + 1 at hb
        omega⟩
    have hji : (inr' d d).toOrderHom j = i := by
      apply Fin.ext
      rw [inr'_eval]
      change d.len + 1 + (i.val - (d.len + 1)) = i.val
      omega
    have hp := congrArg (fun z : C.obj (op d) ↦ z.obj j) hT
    change a.obj ((inr' d d).toOrderHom j) = b.obj ((inr' d d).toOrderHom j) at hp
    simpa only [hji] using hp

-- This fixture also tests an arbitrary original section with these two moving
-- labels. Thinness of the target makes the two-block projection monic.
example (s : (Δ[0] : SSet.{2}) ⟶ comparisonEnd (endpoint 0) (endpoint 1)) :
    Nonempty (SSet.Homotopy (originalEndSectionFiber s movingBase)
      (originalEndSectionFiber
        (diagramEdgeRightTransformation transformation ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1))
        movingBase)) := by
  let := mono_movingTargetProjection
  let : Mono (endTargetFibration (endpoint 0) (endpoint 1)).hom :=
    inferInstanceAs (Mono (pullback.snd (twistedArrowProjection C) (endBaseMap (endpoint 0) (endpoint 1))))
  have h : originalEndSection s =
      originalEndSection
        (diagramEdgeRightTransformation transformation ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1)) := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (endTargetFibration (endpoint 0) (endpoint 1)).hom).1
    rw [Over.w, Over.w]
  have classified : ClassifiedEndSectionMatchesEdge s transformation := by
    rw [classifiedEndSectionMatchesEdge_iff, h]
    let f := originalEndSection
      (diagramEdgeRightTransformation transformation ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1))
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _, by
      change (CartesianMonoidalCategory.fst (endSourceFibration K).left Δ[1] ≫ f.left) ≫
        (endTargetFibration (endpoint 0) (endpoint 1)).hom = _
      rw [Category.assoc, f.w]⟩
  exact originalEndSectionFiber_homotopicOfClassified classified movingBase

end
