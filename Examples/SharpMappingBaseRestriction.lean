module

import HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import LeanFormalizations.Quasicategories.CoherentCylinder

/-! Restriction of a varying family of sections to the two endpoints of an edge. -/

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MorphismProperty SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace SharpMappingBaseRestrictionExamples

noncomputable section

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev ends := (∂Δ[1] : SSet.{0})
private abbrev inclusion : ends ⟶ interval := (boundary 1).ι
private abbrev walk := coherentIso.{0}
private abbrev total := interval ⊗ walk
private abbrev projection : total ⟶ interval := fst _ _

private theorem inclusion_not_iso : ¬ IsIso inclusion := by
  intro h
  let edge : interval _⦋1⦌ := stdSimplex.objMk .id
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id inclusion) (Opposite.op ⦋1⦌)) edge
  change ((inv inclusion).app (Opposite.op ⦋1⦌) edge).val = edge at he
  apply SSet.stdSimplex.notMem_boundary 1
  change edge ∈ (boundary.{0} 1).obj (Opposite.op ⦋1⦌)
  rw [← he]
  exact ((inv inclusion).app (Opposite.op ⦋1⦌) edge).property

private theorem projection_right : IsRightFibration projection := by
  intro n k hk
  exact coherentIso.rlp_cylinder_fst interval _ (monomorphisms.infer_property _)

private theorem projection_cartesian : IsCartesianFibration projection :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 projection_right).1

private theorem identity_cartesian : IsCartesianFibration (𝟙 interval) :=
  isCartesianFibration_of_isIso _

private theorem sourceSquare : IsPullback inclusion (𝟙 ends) (𝟙 interval) inclusion :=
  IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩

private theorem targetSquare : IsPullback (pullback.fst projection inclusion)
    (pullback.snd projection inclusion) projection inclusion :=
  IsPullback.of_hasPullback _ _

private abbrev X := Over.mk (naturalHom (𝟙 interval) identity_cartesian)
private abbrev Y := Over.mk (naturalHom projection projection_cartesian)
private abbrev X' := Over.mk (naturalHom (𝟙 ends)
  (isCartesianFibration_of_isPullback sourceSquare identity_cartesian))
private abbrev Y' := Over.mk (naturalHom (pullback.snd projection inclusion)
  (isCartesianFibration_of_isPullback targetSquare projection_cartesian))

private abbrev edge : interval ⟶ walk := yonedaEquiv.symm coherentIso.hom.edge

private def familyMap : sharp.obj interval ⊗ X.left ⟶ Y.left where
  hom := lift (snd interval interval) (fst interval interval ≫ edge)
  map_mem {_} _ :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 projection_right).2 _

private def family : interval ⟶ (sharpMapOver X Y : SSet.{0}) :=
  (sharpMapOverEquiv interval X Y).symm
    ⟨familyMap, MarkedSSet.hom_ext (by
      change lift (snd interval interval) (fst interval interval ≫ edge) ≫ projection =
        snd interval interval ≫ 𝟙 interval
      rw [lift_fst, Category.comp_id])⟩

private abbrev restriction :=
  sharpMapOverNaturalRestriction identity_cartesian projection_cartesian sourceSquare targetSquare

private def restricted : interval ⊗ ends ⟶ pullback projection inclusion :=
  (sharpMapOverEquiv interval X' Y' (family ≫ restriction)).1.hom

-- The restriction is along a proper inclusion. The family still traces the walking
-- isomorphism in the fiber coordinate and retains the pulled-back base coordinate.
example : ¬ IsIso inclusion ∧ Fibration restriction ∧
    restricted ≫ pullback.fst projection inclusion ≫ snd interval walk =
      fst interval ends ≫ edge ∧
    restricted ≫ pullback.snd projection inclusion = snd interval ends := by
  refine ⟨inclusion_not_iso, fibration_sharpMapOverRestriction identity_cartesian
    projection_cartesian sourceSquare targetSquare, ?_, ?_⟩
  · have h := sharpMapOverRestriction_fst (X := X) (Y := Y) (A := X') (B := Y')
      (isPullback_naturalHom_of_isPullback sourceSquare identity_cartesian)
      (isPullback_naturalHom_of_isPullback targetSquare projection_cartesian) family
    have h' := congrArg MarkedSSet.Hom.hom h
    change restricted ≫ pullback.fst projection inclusion =
      interval ◁ inclusion ≫ (sharpMapOverEquiv interval X Y family).1.hom at h'
    rw [← Category.assoc, h', family, Equiv.apply_symm_apply]
    change (interval ◁ inclusion ≫ lift (snd interval interval) (fst interval interval ≫ edge)) ≫
      snd interval walk = _
    rw [Category.assoc, lift_snd, whiskerLeft_fst_assoc]
  · have h := (sharpMapOverEquiv interval X' Y' (family ≫ restriction)).2
    have h' := congrArg MarkedSSet.Hom.hom h
    change restricted ≫ pullback.snd projection inclusion = snd interval ends ≫ 𝟙 ends at h'
    simpa only [Category.comp_id] using h'

end

end SharpMappingBaseRestrictionExamples
