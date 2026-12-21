module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter4.QuillenTheoremA

import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import HigherToposTheory.Chapter5.IdempotentCompletionInitial
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# Cofinality of idempotent completions

[HTT Lemma 5.1.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=341)
(April 2017, printed p. 323). Dualize the overcategory retraction of Lemma
5.1.4.4 to obtain retract density on the actual undercategory pullback.
Its fully faithful projection has target with an initial identity vertex,
so Lemma 5.1.4.5 gives the weak contractibility required by Theorem 4.1.3.1.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal isInitial_pointUndercategoryIdentity
  joinExtensionsOpIso joinExtensionsOpIso_projection leftFibrations_le_innerFibrations)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A map into a simplicial opposite transports retracts contravariantly on
homotopy categories. Compute the objects using the unit of the nerve adjunction. -/
private theorem nonempty_retract_of_map_op {X Y : SSet.{u}} (g : X ⟶ Y.op)
    {x y : X _⦋0⦌} (ρ : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y)) :
    Nonempty (Retract (HomotopyCategory.mk (opObjEquiv (g.app (op ⦋0⦌) x)))
      (HomotopyCategory.mk (opObjEquiv (g.app (op ⦋0⦌) y)))) := by
  let m : X ⟶ nerve (Y.HomotopyCategoryᵒᵖ) :=
    g ≫ opFunctor.map (nerveAdjunction.unit.app Y) ≫ (nerveOpIso Y.HomotopyCategory).inv
  let F := ((nerveAdjunction.homEquiv X (Cat.of Y.HomotopyCategoryᵒᵖ)).symm m).toFunctor
  have hF (z : X _⦋0⦌) : F.obj (HomotopyCategory.mk z) =
      op (HomotopyCategory.mk (opObjEquiv (g.app (op ⦋0⦌) z))) := by
    have hm : nerveAdjunction.unit.app X ≫ nerveMap F = m :=
      (nerveAdjunction.homEquiv X (Cat.of Y.HomotopyCategoryᵒᵖ)).apply_symm_apply m
    have h := congrArg nerveEquiv (ConcreteCategory.congr_hom (congr_app hm (op ⦋0⦌)) z)
    have hleft : nerveEquiv ((nerveAdjunction.unit.app X ≫ nerveMap F).app (op ⦋0⦌) z) =
        F.obj (HomotopyCategory.mk z) := by
      change F.obj (nerveEquiv ((nerveAdjunction.unit.app X).app (op ⦋0⦌) z)) = _
      rw [nerveAdjunction_unit_vertex]
    have hright : nerveEquiv (m.app (op ⦋0⦌) z) =
        op (HomotopyCategory.mk (opObjEquiv (g.app (op ⦋0⦌) z))) := by
      let v : (nerve Y.HomotopyCategory) _⦋0⦌ :=
        (nerveAdjunction.unit.app Y).app (op ⦋0⦌) (opObjEquiv (g.app (op ⦋0⦌) z))
      have hv := congrArg nerveEquiv (nerveOpIso_inv_app Y.HomotopyCategory v)
      refine hv.trans ?_
      change op (nerveEquiv ((nerveAdjunction.unit.app Y).app (op ⦋0⦌)
        (opObjEquiv (g.app (op ⦋0⦌) z)))) = _
      rw [nerveAdjunction_unit_vertex]
    exact hleft.symm.trans (h.trans hright)
  have r := ρ.map F
  rw [hF x, hF y] at r
  refine ⟨⟨r.r.unop, r.i.unop, ?_⟩⟩
  rw [← unop_comp, r.retract]
  rfl

private theorem simplicialUndercategoryOpIso_projection {K D : SSet.{u}} (p : K ⟶ D) :
    (simplicialUndercategoryOpIso p).hom ≫ simplicialOvercategoryProjection (opFunctor.map p) =
      opFunctor.map (simplicialUndercategoryProjection p) := by
  rw [simplicialUndercategoryOpIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    ← simplicialOvercategoryIsoShared_projection (opFunctor.map p),
    Iso.symm_hom, Iso.inv_hom_id_assoc, joinExtensionsOpIso_projection,
    Functor.mapIso_hom, ← Functor.map_comp, simplicialUndercategoryIsoShared_projection]

private theorem retractDense_undercategoryPullback {K C D : SSet.{u}} [D.Quasicategory]
    (f : C ⟶ D) (p : K ⟶ D)
    (hdense : ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (f.app (op ⦋0⦌) x))))
    (y : (simplicialUndercategory p) _⦋0⦌) :
    ∃ z : (pullback (simplicialUndercategoryProjection p) f) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk
        ((pullback.fst (simplicialUndercategoryProjection p) f).app (op ⦋0⦌) z))) := by
  let q := simplicialUndercategoryProjection p
  let qOp := simplicialOvercategoryProjection (opFunctor.map p)
  let e := simplicialUndercategoryOpIso p
  have he : e.hom ≫ qOp = opFunctor.map q := simplicialUndercategoryOpIso_projection p
  have he' : e.inv ≫ opFunctor.map q = qOp := by rw [← he, Iso.inv_hom_id_assoc]
  let yOp := e.hom.app (op ⦋0⦌) (opObjEquiv.symm y)
  obtain ⟨x, ⟨ρ⟩⟩ := hdense (q.app (op ⦋0⦌) y)
  have : D.op.Quasicategory := quasicategory_op
  obtain ⟨ρOp⟩ := nonempty_retract_of_map_op (opFunctorCompOpFunctorIso.app D).inv ρ
  obtain ⟨R, hRY, hRX, _, _⟩ := exists_weakRetractionDiagram_of_retract ρOp
  have hY : R.objY = qOp.app (op ⦋0⦌) yOp := by
    rw [hRY]
    exact (ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) (opObjEquiv.symm y)).symm
  let xOp : C.op _⦋0⦌ := opObjEquiv.symm x
  have hX : R.objX = (opFunctor.map f).app (op ⦋0⦌) xOp := hRX
  obtain ⟨_, S, hS, hSY, _, _⟩ :=
    exists_weakRetractionDiagram_overcategory_pullback (opFunctor.map f) (opFunctor.map p)
      yOp xOp R hY hX
  let y' := opObjEquiv (e.inv.app (op ⦋0⦌) S.objX)
  have hq : q.app (op ⦋0⦌) y' = f.app (op ⦋0⦌) x := by
    change (e.inv ≫ opFunctor.map q).app (op ⦋0⦌) S.objX = _
    rw [he']
    exact (congrArg WeakRetractionDiagram.objX hS).trans hRX
  let z := pullback.lift (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ _) (SSet.const x)
    (by rw [SSet.const_comp, SSet.const_comp, hq])
  have hfst : (pullback.fst q f).app (op ⦋0⦌) (yonedaEquiv z) = y' := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hy : opObjEquiv (e.inv.app (op ⦋0⦌) S.objY) = y := by
    rw [hSY]
    change (e.hom ≫ e.inv).app (op ⦋0⦌) (opObjEquiv.symm y) = y
    rw [e.hom_inv_id]
    rfl
  refine ⟨yonedaEquiv z, ?_⟩
  change Nonempty (Retract (HomotopyCategory.mk y)
    (HomotopyCategory.mk ((pullback.fst q f).app (op ⦋0⦌) (yonedaEquiv z))))
  rw [hfst, ← hy]
  exact nonempty_retract_of_map_op e.inv S.retractInHomotopyCategory

/-- For a fully faithful and retract-dense functor, the pullback in Quillen's
Theorem A is weakly contractible at every target vertex. -/
theorem isWeaklyContractible_undercategoryPullback_of_fullyFaithful_of_retractDense
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D)
    (hf : SimplicialMap.IsFullyFaithful f)
    (hdense : ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (f.app (op ⦋0⦌) x))))
    (d : D _⦋0⦌) : IsWeaklyContractible
      (pullback f (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ D))) := by
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const d
  let q := simplicialUndercategoryProjection p
  have : InnerFibration q := (innerFibration_iff _).2
    (leftFibrations_le_innerFibrations q ((isLeftFibration_iff_leftFibrations q).1
      (isLeftFibration_simplicialUndercategoryProjection p)))
  have : (simplicialUndercategory p).Quasicategory := quasicategory_of_innerFibration q
  have : InnerFibration (pullback.snd q f) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback q f) ((innerFibration_iff q).1 inferInstance))
  have : (pullback q f).Quasicategory := quasicategory_of_innerFibration (pullback.snd q f)
  have h := IsFinal.map_iso (isInitial_pointUndercategoryIdentity d)
    (SSet.opFunctor.mapIso (simplicialUndercategoryIsoShared p).symm)
  exact (isWeaklyContractible_iff_of_iso (pullbackSymmetry f q)).2
    (isWeaklyContractible_of_fullyFaithful_of_retractDense (pullback.fst q f)
      (isFullyFaithful_pullback_fst_of_innerFibration q f hf)
      (retractDense_undercategoryPullback f p hdense) h)

/-- **HTT Lemma 5.1.4.6.** A functor exhibiting its target as an idempotent
completion is cofinal. Full faithfulness and retract density suffice. -/
theorem isCofinal_of_fullyFaithful_of_retractDense {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f)
    (hdense : ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (f.app (op ⦋0⦌) x)))) :
    IsCofinal f :=
  (isCofinal_iff_isWeaklyContractible_pullback f).2
    (isWeaklyContractible_undercategoryPullback_of_fullyFaithful_of_retractDense f hf hdense)

end HigherToposTheory
