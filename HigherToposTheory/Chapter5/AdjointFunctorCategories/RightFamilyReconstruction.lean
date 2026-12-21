module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet Opposite
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories
noncomputable section
set_option backward.isDefEq.respectTransparency false

private def oppositeFamily {A K : SSet.{u}} (q : A.op ⟶ K) : A ⟶ K.op :=
  (opFunctorCompOpFunctorIso.app A).inv ≫ opFunctor.map q

@[reassoc]
private theorem oppositeFamily_op {A K : SSet.{u}} (q : A.op ⟶ K) :
    opFunctor.map (oppositeFamily q) ≫ (opFunctorCompOpFunctorIso.app K).hom = q := by
  rw [oppositeFamily, Functor.map_comp, Category.assoc]
  change _ ≫ (opFunctor ⋙ opFunctor).map q ≫ opFunctorCompOpFunctorIso.hom.app K = _
  rw [opFunctorCompOpFunctorIso.hom.naturality, Functor.id_map]
  have h : opFunctor.map (opFunctorCompOpFunctorIso.app A).inv =
      (opFunctorCompOpFunctorIso.app A.op).inv := rfl
  rw [h]
  change (opFunctorCompOpFunctorIso.app A.op).inv ≫ (opFunctorCompOpFunctorIso.app A.op).hom ≫ q = q
  rw [Iso.inv_hom_id_assoc]

/-- Extend the given family of right adjoints by its actual evaluation.
Every vertex of the extension already occurs on the prescribed parameter. -/
theorem extendRightFamilyOfEvaluation {C D A K : SSet.{u}} (j : A ⟶ K)
    (hj : Function.Surjective (j.app (op ⦋0⦌)))
    (r : A ⟶ (FunRight D C : SSet).op)
    (R : D ⊗ K.op ⟶ C) (hR : D ◁ opFunctor.map j ≫ R = rightFamily r) :
    ∃ r' : K ⟶ (FunRight D C : SSet).op, j ≫ r' = r ∧ rightFamily r' = R := by
  let F := (FunRight D C : SSet)
  let r₀ : A.op ⟶ F := opFunctor.map r ≫ (opFunctorCompOpFunctorIso.app F).hom
  let q : K.op ⟶ functorSimplicialSet D C := curry R
  have hq : opFunctor.map j ≫ q = r₀ ≫ (FunRight D C).ι := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact hR
  have hj' : Function.Surjective ((opFunctor.map j).app (op ⦋0⦌)) := by
    intro x
    obtain ⟨v, hv⟩ := hj (SSet.opObjEquiv x)
    refine ⟨SSet.opObjEquiv.symm v, SSet.opObjEquiv.injective ?_⟩
    change j.app (op ⦋0⦌) (SSet.opObjEquiv (SSet.opObjEquiv.symm v)) = SSet.opObjEquiv x
    rw [Equiv.apply_symm_apply, hv]
  have hrange : Subcomplex.range q ≤ FunRight D C := by
    rintro ⟨d⟩ _ ⟨s, rfl⟩ z
    have hn := ConcreteCategory.congr_hom (q.naturality z.op) s
    change q.app (op ⦋0⦌) (K.op.map z.op s) =
      (functorSimplicialSet D C).map z.op (q.app (op d) s) at hn
    rw [← hn]
    obtain ⟨v, hv⟩ := hj' (K.op.map z.op s)
    have hz := ConcreteCategory.congr_hom (congr_app hq (op ⦋0⦌)) v
    rw [NatTrans.comp_app, NatTrans.comp_app] at hz
    change q.app (op ⦋0⦌) ((opFunctor.map j).app (op ⦋0⦌) v) = (r₀.app _ v).val at hz
    rw [hv] at hz
    exact (mem_fullSubcategory_obj_zero _ _).1 (hz.symm ▸ (r₀.app _ v).property)
  let q' : K.op ⟶ F := (FunRight D C).lift q hrange
  have hq' : opFunctor.map j ≫ q' = r₀ := by
    apply (cancel_mono (FunRight D C).ι).1
    rw [Category.assoc, show q' ≫ (FunRight D C).ι = q from Subcomplex.lift_ι _ _, hq]
  let r' := oppositeFamily q'
  refine ⟨r', ?_, ?_⟩
  · let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
    apply opFunctor.map_injective
    apply (cancel_mono (opFunctorCompOpFunctorIso.app F).hom).1
    rw [Functor.map_comp, Category.assoc, show opFunctor.map r' ≫ _ = q' from oppositeFamily_op q',
      hq']
  · change uncurry (opFunctor.map r' ≫ (opFunctorCompOpFunctorIso.app F).hom ≫
      (FunRight D C).ι) = R
    rw [← Category.assoc, oppositeFamily_op q']
    rw [show q' ≫ (FunRight D C).ι = q from Subcomplex.lift_ι _ _, uncurry_curry]

end
end HigherToposTheory.AdjointFunctorCategories
