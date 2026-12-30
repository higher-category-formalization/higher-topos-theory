module

public import HigherToposTheory.Chapter7.SmallProObjects
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.CompactYonedaInInd

/-!
# Left exact functors on a small ∞-category with finite limits

Two families of functors `C ⟶ spaces` for HTT Remark 7.1.6.2. The corepresentable functors belong
to `Pro(C)`, so they are left exact. The constant functor at the empty space is not left exact, so
it is a presheaf on `C.op` which is not an Ind-object.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace SmallProObjectsExample

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

/-- Every vertex of `C.op` has a left exact functor `C ⟶ spaces`, the one it corepresents. -/
theorem exists_isLeftExact_corepresentable (hC : AdmitsFiniteColimits C.op) (c : C.op _⦋0⦌) :
    ∃ f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u},
      presheafOpOfFunctor f = printedYonedaVertex c ∧ IsLeftExact f := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨f, hf⟩ := exists_presheafOpOfFunctor_eq (C := C) (printedYonedaVertex c)
  refine ⟨f, hf, (isIndObject_op_iff_isLeftExact hC f).1 ?_⟩
  rw [hf]
  exact isIndObject_printedYonedaVertex Cardinal.isRegular_aleph0 c

/-- The space without points. -/
abbrev emptyKan : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PEmpty)

omit [C.Quasicategory] in
/-- The constant functor at the empty space is not an Ind-object of `C.op`. -/
theorem not_isIndObject_const_empty {κ : Cardinal.{u}} (hC : IsKappaClosed C.op κ) :
    ¬ IsIndObject C.op κ (presheafOpOfFunctor (C := C)
      (SSet.const (spaces.ofKan emptyKan.{u}))) := by
  intro h
  let L := (SSet.uliftFunctor.{u + 1, u}).obj C
  let c : L ⟶ spaces.{u} := SSet.const (spaces.ofKan emptyKan.{u})
  have hL := (isIndObject_op_iff_isKappaLeftExact hC c).1 h
  have hLC : IsKappaClosed L.op κ := hC.uliftFunctor
  obtain ⟨-, hreg, hcone⟩ :=
    (isKappaLeftExact_iff_isKappaCofiltered_pointedPullback hLC c).1 hL
  let K : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
  have hK : IsEmpty K.N := ⟨fun x ↦ x.simplex.property.elim⟩
  obtain ⟨g, -⟩ := hcone (K := K) (hasCardinalLT_of_finite _ _ hreg.aleph0_le)
    ((Subcomplex.isInitialBot).to _)
  let e : (pullback pointedSpacesProjection.{u} c) _⦋0⦌ :=
    opObjEquiv (yonedaEquiv (simplicialRightConePoint.app K ≫ g))
  let t : (Δ[0] : SSet.{u + 1}) ⟶ pullback pointedSpacesProjection.{u} c := yonedaEquiv.symm e
  let z : (Δ[0] : SSet.{u + 1}) ⟶ pointedSpaceFiber (spaces.ofKan emptyKan.{u}) :=
    pullback.lift (𝟙 _) (t ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const])
  obtain ⟨r, -⟩ := liftedSpaceToPointedFiber_inverse emptyKan.{u}
  exact (yonedaEquiv (z ≫ r)).down.elim

end

end SmallProObjectsExample
