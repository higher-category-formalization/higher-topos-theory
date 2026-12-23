module

public import HigherToposTheory.Chapter4.KanComplexOpposite
public import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
public import HigherToposTheory.Chapter5.CoherentNerveHomFibers
public import HigherToposTheory.Chapter5.UndercategoryFiberOpposite
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Mapping spaces of undercategories of a coherent nerve
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
  hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv rightMappingSpace_kanComplex
open HigherToposTheory.FiberwiseKanMap (oppositePoint oppositeSpatialFiberIso
  oppositeSpatialFiberIso_hom_fst oppositeSpatialFiberIso_hom_fst_assoc)
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local notation "ν" => coherentNerveVertex

/-- The arrow shape is its own opposite. -/
def arrowShapeOpIso : (Δ[1] : SSet.{u}) ≅ ArrowShape.{u}.op :=
  (stdSimplex.opIso ⦋1⦌).symm ≪≫ opFunctor.mapIso arrowShapeIso.symm

theorem arrowShapeOpIso_hom_arrowCone {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    arrowShapeOpIso.hom ≫ opFunctor.map (arrowCone f) = opEdgeMap f := by
  rw [arrowShapeOpIso, arrowCone, opEdgeMap, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
    Iso.symm_hom, Iso.symm_hom, ← Functor.map_comp, Iso.inv_hom_id_assoc]

theorem δ_zero_arrowShapeOpIso : stdSimplex.δ (0 : Fin 2) ≫ arrowShapeOpIso.{u}.hom =
    (stdSimplex.opIso ⦋0⦌).symm.hom ≫ opFunctor.map sourcePoint := by
  have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
  rw [SimplexCategory.rev_map_δ] at h
  change stdSimplex.δ 0 ≫ (stdSimplex.opIso ⦋1⦌).inv =
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 1) at h
  rw [arrowShapeOpIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, h,
    Category.assoc, Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp,
    ← sourcePoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem δ_one_arrowShapeOpIso : stdSimplex.δ (1 : Fin 2) ≫ arrowShapeOpIso.{u}.hom =
    (stdSimplex.opIso ⦋0⦌).symm.hom ≫ opFunctor.map targetPoint := by
  have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
  rw [SimplexCategory.rev_map_δ] at h
  change stdSimplex.δ 1 ≫ (stdSimplex.opIso ⦋1⦌).inv =
    (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 0) at h
  rw [arrowShapeOpIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, h,
    Category.assoc, Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp,
    ← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem join_points_hom_ext {X : SSet.{u}} (i : X ≅ (Δ[1] : SSet.{u}))
    {φ ψ : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X}
    (hl : simplicialJoinInl _ _ ≫ φ = simplicialJoinInl _ _ ≫ ψ)
    (hr : simplicialJoinInr _ _ ≫ φ = simplicialJoinInr _ _ ≫ ψ) : φ = ψ := by
  rw [← cancel_mono i.hom]
  refine simplicialJoinStd_hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.hom) hl).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.hom) hr).trans (Category.assoc _ _ _))

/-- Reversing the join of two points. -/
private theorem join_opIso_std : simplicialJoinBifunctor.map
      ((stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (joinOpIso Δ[0] Δ[0]).inv ≫ opFunctor.map arrowShapeIso.hom =
    (simplicialJoinStdIso 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv := by
  have h (i : Fin 2) : stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
    have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i)
    rwa [SimplexCategory.rev_map_δ] at h
  have h₁ : simplicialJoinInr _ _ ≫ (joinOpIso.{u} Δ[0] Δ[0]).inv =
      opFunctor.map (simplicialJoinInl Δ[0] Δ[0]) :=
    (Iso.eq_comp_inv _).2 (simplicialJoinOpIso_inl.{u} Δ[0] Δ[0]) |>.symm
  have h₂ : simplicialJoinInl _ _ ≫ (joinOpIso.{u} Δ[0] Δ[0]).inv =
      opFunctor.map (simplicialJoinInr Δ[0] Δ[0]) :=
    (Iso.eq_comp_inv _).2 (simplicialJoinOpIso_inr.{u} Δ[0] Δ[0]) |>.symm
  have h₃ : simplicialJoinInl _ _ ≫ (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := sourcePoint_arrowShapeIso
  have h₄ : simplicialJoinInr _ _ ≫ (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := targetPoint_arrowShapeIso
  apply join_points_hom_ext (stdSimplex.opIso ⦋1⦌)
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), h₂, ← Category.assoc (simplicialJoinInl _ _), h₃, h,
      ← Functor.map_comp]
    exact congrArg (fun k ↦ (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map k) h₄
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), h₁, ← Category.assoc (simplicialJoinInr _ _), h₄, h,
      ← Functor.map_comp]
    exact congrArg (fun k ↦ (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map k) h₃

variable {A : SmallSimplicialCategory.{u}} {C : SSet.{u}} (e : C.op ≅ simplicialNerveFunctor.obj A)
  {a b c : A} {u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)} {f g : (Δ[1] : SSet.{u}) ⟶ C}
  (hf : opEdgeMap f ≫ e.hom = (coherentNerveEdgeOfPoint u).val)
  (w : CoherentNerveEdge a c) (hg : opEdgeMap g ≫ e.hom = w.val)

include hf in
private theorem hp : arrowShapeOpIso.hom ≫ opFunctor.map (arrowCone f) ≫ e.hom =
    (coherentNerveEdgeOfPoint u).val := by
  rw [← Category.assoc, arrowShapeOpIso_hom_arrowCone, hf]

include hg in
private theorem hx : oppositePoint (targetPoint ≫ arrowCone g) ≫ e.hom = SSet.const (ν a) := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ w.val = SSet.const (ν a) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (coherentNerveVertexEquiv A).injective (w.property.1.trans (Equiv.apply_symm_apply _ _).symm)
  rw [← h, ← hg, arrowCone, targetPoint_arrowShapeIso_assoc, ← Category.assoc, opEdgeMap_endpoint]
  rfl

private theorem hp_source : (stdSimplex.opIso ⦋0⦌).symm.hom ≫
      opFunctor.map (sourcePoint ≫ arrowCone f) ≫ e.hom =
    stdSimplex.δ (0 : Fin 2) ≫ (arrowShapeOpIso.hom ≫ opFunctor.map (arrowCone f) ≫ e.hom) := by
  rw [Functor.map_comp, ← Category.assoc _ arrowShapeOpIso.hom, δ_zero_arrowShapeOpIso]
  simp only [Category.assoc]

private theorem hp_target : (stdSimplex.opIso ⦋0⦌).symm.hom ≫
      opFunctor.map (targetPoint ≫ arrowCone f) ≫ e.hom =
    stdSimplex.δ (1 : Fin 2) ≫ (arrowShapeOpIso.hom ≫ opFunctor.map (arrowCone f) ≫ e.hom) := by
  rw [Functor.map_comp, ← Category.assoc _ arrowShapeOpIso.hom, δ_one_arrowShapeOpIso]
  simp only [Category.assoc]

/-- The composition space of `f` is opposite to the postcomposition space of `u`. -/
def compositionSpaceOpIso : (CompositionSpace (arrowCone f) (targetPoint ≫ arrowCone g)).op ≅
    PostcompositionSpace a u :=
  undercategoryFiberOpIso arrowShapeOpIso e (hp e hf) (hx e w hg)

/-- Restriction to the source of `f`. -/
def sourceFiberOpIso : (simplicialUndercategoryFiber (sourcePoint ≫ arrowCone f)
      (targetPoint ≫ arrowCone g)).op ≅ HigherToposTheory.rightMappingSpace (ν a) (ν c) :=
  undercategoryFiberOpIso (stdSimplex.opIso ⦋0⦌).symm e ((hp_source e).trans
    (by rw [hp e hf, stdSimplex_δ_zero_coherentNerveEdgeOfPoint])) (hx e w hg)

/-- Restriction to the target of `f`. -/
def targetFiberOpIso : (simplicialUndercategoryFiber (targetPoint ≫ arrowCone f)
      (targetPoint ≫ arrowCone g)).op ≅ HigherToposTheory.rightMappingSpace (ν a) (ν b) :=
  undercategoryFiberOpIso (stdSimplex.opIso ⦋0⦌).symm e ((hp_target e).trans
    (by rw [hp e hf, stdSimplex_δ_one_coherentNerveEdgeOfPoint])) (hx e w hg)

theorem compositionSpaceOpIso_target :
    (compositionSpaceOpIso e hf w hg).hom ≫ postcompositionTarget a u =
      opFunctor.map (simplicialUndercategoryFiberRestrict (arrowCone f) sourcePoint
        (targetPoint ≫ arrowCone g)) ≫ (sourceFiberOpIso e hf w hg).hom :=
  undercategoryFiberOpIso_restrict _ e _ _ sourcePoint (stdSimplex.δ 0) _ δ_zero_arrowShapeOpIso _

theorem compositionSpaceOpIso_source :
    (compositionSpaceOpIso e hf w hg).hom ≫ postcompositionSource a u =
      opFunctor.map (simplicialUndercategoryFiberRestrict (arrowCone f) targetPoint
        (targetPoint ≫ arrowCone g)) ≫ (targetFiberOpIso e hf w hg).hom :=
  undercategoryFiberOpIso_restrict _ e _ _ targetPoint (stdSimplex.δ 1) _ δ_one_arrowShapeOpIso _

private theorem sliceArrow_homEquiv {C : SSet.{u}} (f g : ArrowShape.{u} ⟶ C)
    (h : sourcePoint ≫ g = sourcePoint ≫ f) : (simplicialUndercategoryHomEquiv (sourcePoint ≫ f) Δ[0]
      (SSet.const (sliceArrow f g h))).val = g := by
  rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow,
    Equiv.apply_symm_apply]

/-- The point given by `g` corresponds to the point given by `w`. -/
theorem originalPointStrict_sourceFiberOpIso
    (h : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f) :
    oppositePoint (originalPointStrict (arrowCone f) (arrowCone g) h) ≫
        (sourceFiberOpIso e hf w hg).hom =
      SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w) ≫ homToNerve a c := by
  apply simplicialOvercategoryFiber_hom_ext
  have h₁ : SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w) ≫ homToNerve a c =
      SSet.yonedaEquiv.symm ((homToNerve a c).app (op ⦋0⦌) (coherentNerveEdgeEquiv a c w)) :=
    SSet.yonedaEquiv.injective (by simp)
  have h₂ := rightMappingSpaceHomEquiv_vertex
    ((homToNerve a c).app (op ⦋0⦌) (coherentNerveEdgeEquiv a c w))
  rw [rightMappingSpaceEdgeEquiv_homToNerve, Equiv.symm_apply_apply, ← hg] at h₂
  rw [rightMappingSpaceHomEquiv_val] at h₂
  rw [h₁]
  refine Eq.trans ?_ h₂.symm
  have h₃ := undercategoryFiberOpIso_homEquiv (stdSimplex.opIso ⦋0⦌).symm e ((hp_source e).trans
    (by rw [hp e hf, stdSimplex_δ_zero_coherentNerveEdgeOfPoint])) (hx e w hg)
    (originalPointStrict (arrowCone f) (arrowCone g) h)
  rw [originalPointStrict_fst, sliceArrow_homEquiv] at h₃
  have h₄ := simplicialOvercategoryFiberHomEquiv_naturality (SSet.const (ν c)) (SSet.const (ν a))
    (stdSimplex.opIso ⦋0⦌).inv (opFunctor.map (originalPointStrict (arrowCone f) (arrowCone g) h) ≫
      (sourceFiberOpIso e hf w hg).hom)
  rw [oppositePoint, Category.assoc]
  refine h₄.trans ((congrArg (simplicialJoinBifunctor.map _ ≫ ·) h₃).trans ?_)
  have h₅ : simplicialJoinBifunctor.map ((stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv) =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) := by
    rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  have h₆ : opFunctor.map (arrowCone g) = opFunctor.map arrowShapeIso.hom ≫ opFunctor.map g :=
    opFunctor.map_comp _ _
  rw [Iso.symm_hom, reassoc_of% h₅, h₆, opEdgeMap]
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans join_opIso_std)).trans (Category.assoc _ _ _)))

end

end HigherToposTheory
