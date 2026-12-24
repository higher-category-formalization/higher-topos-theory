module

public import HigherToposTheory.Chapter5.UndercategoryHomFibers
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter5.CoherentNerveTriangles
import all HigherToposTheory.Chapter5.UndercategoryHomFibers
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Triangles given by points of mapping spaces of undercategories

Let `f : x ⟶ y` and `g : x ⟶ z` be edges of a simplicial set `C`. A point of the mapping space from
`f` to `g` in `C_{x/}` is a triangle of `C` with edges `f`, `ψ : y ⟶ z` and `g`. If `C` is the
coherent nerve of a simplicial category, the triangle has a homotopy from `g` to `ψ ∘ f`. This
module shows that the passage to the opposite category does not change this homotopy.

- `leftMappingSpaceTriangle t`: the triangle given by a point `t` of a mapping space.
- `triangleHomotopy_reverse`: the homotopy of the opposite triangle.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
  hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv
    rightMappingSpace_kanComplex
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open HigherToposTheory.FiberwiseKanMap (oppositePoint)
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "T" => cosimplicialThickening
local notation "ν" => coherentNerveVertex

/-! ### The joins of three points -/

private abbrev arrowPointMap : simplicialJoin ArrowShape.{u} Δ[0] ⟶ Δ[2] :=
  simplicialJoinBifunctor.map (arrowShapeIso.hom ×ₘ 𝟙 _) ≫ (simplicialJoinStdIso 1 0).hom

private abbrev pointArrowMap : simplicialJoin Δ[0] ArrowShape.{u} ⟶ Δ[2] :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ arrowShapeIso.hom) ≫ (simplicialJoinStdIso 0 1).hom

private abbrev arrowPointInv : (Δ[2] : SSet.{u}) ⟶ simplicialJoin ArrowShape Δ[0] :=
  (simplicialJoinStdIso 1 0).inv ≫ simplicialJoinBifunctor.map (arrowShapeIso.inv ×ₘ 𝟙 _)

private abbrev pointArrowInv : (Δ[2] : SSet.{u}) ⟶ simplicialJoin Δ[0] ArrowShape :=
  (simplicialJoinStdIso 0 1).inv ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ arrowShapeIso.inv)

private theorem joinMap_id (X Y : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ 𝟙 Y) = 𝟙 (simplicialJoin X Y) :=
  simplicialJoinBifunctor.map_id _

private theorem arrowPointMap_inv : arrowPointMap.{u} ≫ arrowPointInv = 𝟙 _ := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, prod_comp, Iso.hom_inv_id,
    Category.comp_id, joinMap_id]

private theorem arrowPointInv_map : arrowPointInv.{u} ≫ arrowPointMap = 𝟙 _ := by
  rw [Category.assoc, ← Functor.map_comp_assoc, prod_comp, Iso.inv_hom_id,
    Category.comp_id, joinMap_id, Category.id_comp, Iso.inv_hom_id]

private theorem pointArrowMap_inv : pointArrowMap.{u} ≫ pointArrowInv = 𝟙 _ := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, prod_comp, Iso.hom_inv_id,
    Category.comp_id, joinMap_id]

private theorem pointArrowInv_map : pointArrowInv.{u} ≫ pointArrowMap = 𝟙 _ := by
  rw [Category.assoc, ← Functor.map_comp_assoc, prod_comp, Iso.inv_hom_id,
    Category.comp_id, joinMap_id, Category.id_comp, Iso.inv_hom_id]

private theorem joinStd_ext {p q r : ℕ} {f g : simplicialJoin (Δ[p] : SSet.{u}) Δ[q] ⟶ Δ[r]}
    (hl : simplicialJoinInl _ _ ≫ f = simplicialJoinInl _ _ ≫ g)
    (hr : simplicialJoinInr _ _ ≫ f = simplicialJoinInr _ _ ≫ g) : f = g :=
  simplicialJoinStd_hom_ext hl hr

private theorem inl_arrowPointMap : simplicialJoinInl ArrowShape.{u} Δ[0] ≫ arrowPointMap =
    arrowShapeIso.hom ≫ stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) := by
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    HigherToposTheory.simplicialJoinStdIso_inl]

private theorem inr_arrowPointMap : simplicialJoinInr ArrowShape.{u} Δ[0] ≫ arrowPointMap =
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) := by
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    HigherToposTheory.simplicialJoinStdIso_inr, Category.id_comp]

/-- Reversing the join of an arrow and a point. -/
private theorem join_opIso_triangle : simplicialJoinBifunctor.map
      ((stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ arrowShapeOpIso.hom) ≫
        (oppositeJoinSwapIso ArrowShape Δ[0]).inv ≫ opFunctor.map arrowPointMap =
    (simplicialJoinStdIso 0 1).hom ≫ (stdSimplex.opIso ⦋2⦌).inv := by
  have h₁ : simplicialJoinInr _ _ ≫ (oppositeJoinSwapIso.{u} ArrowShape Δ[0]).inv =
      opFunctor.map (simplicialJoinInl ArrowShape Δ[0]) :=
    (Iso.eq_comp_inv _).2 (simplicialJoinOpIso_inl.{u} ArrowShape Δ[0]) |>.symm
  have h₂ : simplicialJoinInl _ _ ≫ (oppositeJoinSwapIso.{u} ArrowShape Δ[0]).inv =
      opFunctor.map (simplicialJoinInr ArrowShape Δ[0]) :=
    (Iso.eq_comp_inv _).2 (simplicialJoinOpIso_inr.{u} ArrowShape Δ[0]) |>.symm
  rw [← cancel_mono (stdSimplex.opIso ⦋2⦌).hom, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  have r₀ : SimplexCategory.rev.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
      AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ := by
    ext i : 3
    fin_cases i
    rfl
  have r₁ : SimplexCategory.rev.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
      AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ := by
    ext i : 3
    fin_cases i <;> rfl
  apply joinStd_ext
  · have h := stdSimplex_opIso_inv_naturality.{u} (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌)
    rw [r₀] at h
    refine Eq.trans ?_ (HigherToposTheory.simplicialJoinStdIso_inl 0 1).symm
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, reassoc_of% h₂]
    refine (congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (stdSimplex.opIso ⦋2⦌).hom) ((opFunctor.map_comp _ _).symm.trans
        (congrArg opFunctor.map inr_arrowPointMap))))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))
  · have h := stdSimplex_opIso_inv_naturality.{u} (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)
    rw [r₁] at h
    refine Eq.trans ?_ (HigherToposTheory.simplicialJoinStdIso_inr 0 1).symm
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, reassoc_of% h₁]
    refine (congrArg (arrowShapeOpIso.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (stdSimplex.opIso ⦋2⦌).hom) ((opFunctor.map_comp _ _).symm.trans
        ((congrArg opFunctor.map inl_arrowPointMap).trans (opFunctor.map_comp _ _)))))).trans ?_
    have h' : arrowShapeOpIso.{u}.hom ≫ opFunctor.map arrowShapeIso.hom =
        (stdSimplex.opIso ⦋1⦌).inv := by
      rw [arrowShapeOpIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.symm_hom,
        Iso.symm_hom, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
    rw [Category.assoc, reassoc_of% h']
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))

/-! ### The triangle of a point -/

variable {C : SSet.{u}}

/-- The triangle given by a point of a mapping space of an undercategory `C_{x/}`. Its vertices are
`x` and the two objects of `C` below the source and the target. -/
def leftMappingSpaceTriangle {p : (Δ[0] : SSet.{u}) ⟶ C} {y z : (simplicialUndercategory p) _⦋0⦌}
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace y z) : (Δ[2] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 1).inv ≫
    (simplicialUndercategoryHomEquiv p Δ[1] (leftMappingSpaceEdge t)).val

/-- The triangle given by a point of the composition space. -/
private def compositionTriangle {f : ArrowShape.{u} ⟶ C} {p : (Δ[0] : SSet.{u}) ⟶ C}
    (t : (Δ[0] : SSet.{u}) ⟶ CompositionSpace f p) : (Δ[2] : SSet.{u}) ⟶ C :=
  arrowPointInv ≫ (simplicialUndercategoryHomEquiv f Δ[0] (t ≫ pullback.fst _ _)).val

variable {A : SmallSimplicialCategory.{u}} (e : C.op ≅ simplicialNerveFunctor.obj A)
  {a b c : A} {u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)} {f g : (Δ[1] : SSet.{u}) ⟶ C}
  (hf : opEdgeMap f ≫ e.hom = (coherentNerveEdgeOfPoint u).val)
  (w : CoherentNerveEdge a c) (hg : opEdgeMap g ≫ e.hom = w.val)

private theorem postcompositionTriangle_compositionSpaceOpIso
    (t : (Δ[0] : SSet.{u}) ⟶ CompositionSpace (arrowCone f) (targetPoint ≫ arrowCone g)) :
    postcompositionTriangle (oppositePoint t ≫ (compositionSpaceOpIso e hf w hg).hom) =
      SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (compositionTriangle t) ≫
        e.hom) := by
  rw [postcompositionTriangle]
  refine congrArg SSet.yonedaEquiv ?_
  rw [Iso.inv_comp_eq]
  have h₃ := undercategoryFiberOpIso_homEquiv arrowShapeOpIso e (hp e hf) (hx e w hg) t
  have h₄ := simplicialOvercategoryFiberHomEquiv_naturality (coherentNerveEdgeOfPoint u).val
    (SSet.const (ν a)) (stdSimplex.opIso ⦋0⦌).inv
      (opFunctor.map t ≫ (compositionSpaceOpIso e hf w hg).hom)
  refine (congrArg (fun m ↦ (simplicialOvercategoryFiberHomEquiv _ _ _ m).val)
    (Category.assoc _ _ _)).trans ?_
  refine h₄.trans ((congrArg (simplicialJoinBifunctor.map _ ≫ ·) h₃).trans ?_)
  have h₅ : simplicialJoinBifunctor.map ((stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ 𝟙 Δ[1]) ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ arrowShapeOpIso.{u}.hom) =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ arrowShapeOpIso.hom) := by
    rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  have h₆ : (simplicialUndercategoryHomEquiv (arrowCone f) Δ[0] (t ≫ pullback.fst _ _)).val =
      arrowPointMap ≫ compositionTriangle t := by
    rw [compositionTriangle, ← Category.assoc, arrowPointMap_inv, Category.id_comp]
  rw [reassoc_of% h₅, h₆]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((congrArg (· ≫ e.hom)
    (opFunctor.map_comp _ _)).trans (Category.assoc _ _ _)))).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ opFunctor.map (compositionTriangle t) ≫ e.hom)
    join_opIso_triangle.{u}).trans (Category.assoc _ _ _))
  simp only [Category.assoc]

end

end HigherToposTheory
