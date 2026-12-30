module

public import HigherToposTheory.Chapter5.UndercategoryHomFibers
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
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
- `exists_equivalence_leftMappingSpace_undercategory`: the mapping space of the undercategory as a
  homotopy fibre of a composition map, with its description on points by triangles.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
  hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv
    rightMappingSpace_kanComplex
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open HigherToposTheory.FiberwiseKanMap (oppositePoint)
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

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

private theorem join_points_hom_ext' {r : ℕ} {f g : ArrowShape.{u} ⟶ Δ[r]}
    (hl : simplicialJoinInl _ _ ≫ f = simplicialJoinInl _ _ ≫ g)
    (hr : simplicialJoinInr _ _ ≫ f = simplicialJoinInr _ _ ≫ g) : f = g :=
  joinStd_ext hl hr

private theorem arrowPoint_ext {f g : simplicialJoin ArrowShape.{u} Δ[0] ⟶ Δ[2]}
    (hl : simplicialJoinInl _ _ ≫ f = simplicialJoinInl _ _ ≫ g)
    (hr : simplicialJoinInr _ _ ≫ f = simplicialJoinInr _ _ ≫ g) : f = g := by
  have h : simplicialJoinBifunctor.map (arrowShapeIso.{u}.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f =
      simplicialJoinBifunctor.map (arrowShapeIso.{u}.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g := by
    apply joinStd_ext
    · rw [reassoc_of% simplicialJoinInl_naturality arrowShapeIso.{u}.inv (𝟙 (Δ[0] : SSet.{u})),
        reassoc_of% simplicialJoinInl_naturality arrowShapeIso.{u}.inv (𝟙 (Δ[0] : SSet.{u})), hl]
    · rw [reassoc_of% simplicialJoinInr_naturality arrowShapeIso.{u}.inv (𝟙 (Δ[0] : SSet.{u})),
        reassoc_of% simplicialJoinInr_naturality arrowShapeIso.{u}.inv (𝟙 (Δ[0] : SSet.{u})), hr]
  have h' := congrArg (simplicialJoinBifunctor.map (arrowShapeIso.{u}.hom ×ₘ 𝟙 Δ[0]) ≫ ·) h
  simpa only [← Functor.map_comp_assoc, prod_comp, Iso.hom_inv_id, Category.comp_id, joinMap_id,
    Category.id_comp] using h'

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

private theorem map_inl_leftMappingSpaceTriangle {p : (Δ[0] : SSet.{u}) ⟶ C}
    {y z : (simplicialUndercategory p) _⦋0⦌} (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace y z) :
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ leftMappingSpaceTriangle t = p := by
  have h : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
      (simplicialJoinStdIso 0 1).inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] := by
    rw [← HigherToposTheory.simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [leftMappingSpaceTriangle]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (simplicialUndercategoryHomEquiv p Δ[1] (leftMappingSpaceEdge t)).property

/-- The last edge of the triangle of `t` is the edge of `C` under `t`. -/
private theorem map_inr_leftMappingSpaceTriangle {p : (Δ[0] : SSet.{u}) ⟶ C}
    {y z : (simplicialUndercategory p) _⦋0⦌} (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace y z) :
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫ leftMappingSpaceTriangle t =
      leftMappingSpaceEdge t ≫ simplicialUndercategoryProjection p := by
  have h : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
      (simplicialJoinStdIso 0 1).inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
    rw [← HigherToposTheory.simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [leftMappingSpaceTriangle, simplicialUndercategoryProjection_homEquiv]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)

/-- The triangle given by a point of the composition space. -/
private def compositionTriangle {f : ArrowShape.{u} ⟶ C} {p : (Δ[0] : SSet.{u}) ⟶ C}
    (t : (Δ[0] : SSet.{u}) ⟶ CompositionSpace f p) : (Δ[2] : SSet.{u}) ⟶ C :=
  arrowPointInv ≫ (simplicialUndercategoryHomEquiv f Δ[0] (t ≫ pullback.fst _ _)).val

private theorem coneVertexIso_homEquiv {K U : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (s : U ⟶ simplicialUndercategory f) :
    (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f) (simplicialJoin Δ[0] U)
      (simplicialUndercategoryHomEquiv _ U
        (s ≫ (simplicialUndercategoryConeVertexIso f).hom)).val).val =
      (simplicialJoinAssocIso K Δ[0] U).inv ≫ (simplicialUndercategoryHomEquiv f U s).val := by
  let V := simplicialUndercategory f
  let P : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f) :=
    SSet.const ((simplicialUndercategoryVertexEquiv _).symm ⟨f, rfl⟩)
  have h₁ : (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ f) (simplicialJoin Δ[0] V)
      (simplicialUndercategoryHomEquiv P V (simplicialUndercategoryConeVertexIso f).hom).val).val =
      (simplicialJoinAssocIso K Δ[0] V).inv ≫ (simplicialUndercategoryHomEquiv f V (𝟙 V)).val := by
    simp only [simplicialUndercategoryConeVertexIso]
    exact (congrArg (fun k : { k : simplicialJoin Δ[0] V ⟶ _ // simplicialJoinInl Δ[0] V ≫ k = P } ↦
      (simplicialUndercategoryHomEquiv _ (simplicialJoin Δ[0] V) k.val).val)
      ((simplicialUndercategoryHomEquiv P V).apply_symm_apply _)).trans (congrArg Subtype.val
        ((simplicialUndercategoryHomEquiv _ (simplicialJoin Δ[0] V)).apply_symm_apply _))
  have h₂ : (simplicialUndercategoryHomEquiv f U s).val =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ s) ≫ (simplicialUndercategoryHomEquiv f V (𝟙 V)).val := by
    rw [← simplicialUndercategoryHomEquiv_naturality, Category.comp_id]
  have h₃ : simplicialJoinBifunctor.map
      (𝟙 K ×ₘ simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ s)) ≫ (simplicialJoinAssocIso K Δ[0] V).inv =
      (simplicialJoinAssocIso K Δ[0] U).inv ≫
        simplicialJoinBifunctor.map (𝟙 (simplicialJoin K Δ[0]) ×ₘ s) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    have h := simplicialJoinAssocIso_naturality (𝟙 K) (𝟙 (Δ[0] : SSet.{u})) s
    rw [joinMap_id] at h
    exact h.symm
  refine (congrArg (fun k ↦ (simplicialUndercategoryHomEquiv _ (simplicialJoin Δ[0] U) k).val)
    (simplicialUndercategoryHomEquiv_naturality P s _)).trans ?_
  rw [simplicialUndercategoryHomEquiv_naturality, h₁, h₂, reassoc_of% h₃]

private theorem pointArrowInv_assoc :
    pointArrowInv.{u} ≫ (simplicialJoinAssocIso Δ[0] Δ[0] Δ[0]).inv = arrowPointInv := by
  have a₁ : SimplexCategory.δ (1 : Fin 2) ≫ AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ =
      AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ := by
    ext i : 3
    fin_cases i
    rfl
  have a₂ : SimplexCategory.δ (0 : Fin 2) ≫ AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ =
      SimplexCategory.δ (1 : Fin 2) ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ := by
    ext i : 3
    fin_cases i
    rfl
  have a₃ : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
      SimplexCategory.δ (0 : Fin 2) ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ := by
    ext i : 3
    fin_cases i
    rfl
  have key : (simplicialJoinAssocIso Δ[0] Δ[0] Δ[0]).hom ≫ pointArrowMap.{u} = arrowPointMap := by
    have b₁ : simplicialJoinInl ArrowShape Δ[0] ≫ (simplicialJoinAssocIso Δ[0] Δ[0] Δ[0]).hom ≫
        pointArrowMap.{u} = simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom := by
      rw [reassoc_of% inl_simplicialJoinAssocIso_hom.{u} Δ[0] Δ[0] Δ[0], ← Functor.map_comp_assoc, prod_comp,
        Category.comp_id, ← sourcePoint_arrowShapeIso]
    have b₂ : simplicialJoinInr ArrowShape Δ[0] ≫ (simplicialJoinAssocIso Δ[0] Δ[0] Δ[0]).hom ≫
        pointArrowMap.{u} = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map
          (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
      have h : simplicialJoinInr ArrowShape Δ[0] ≫ (simplicialJoinAssocIso.{u} Δ[0] Δ[0] Δ[0]).hom =
          simplicialJoinInr Δ[0] Δ[0] ≫ simplicialJoinInr Δ[0] (simplicialJoin Δ[0] Δ[0]) := by
        rw [← mapInr_simplicialJoinAssocIso_hom, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      rw [reassoc_of% h, reassoc_of% simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u}))
        arrowShapeIso.{u}.hom, HigherToposTheory.simplicialJoinStdIso_inr,
        ← targetPoint_arrowShapeIso, Category.assoc]
    refine arrowPoint_ext (join_points_hom_ext' ?_ ?_) ?_
    · rw [b₁, inl_arrowPointMap, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
        HigherToposTheory.simplicialJoinStdIso_inl, ← Category.assoc, sourcePoint_arrowShapeIso,
        ← a₁, Functor.map_comp]
      rfl
    · rw [b₁, inl_arrowPointMap, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        HigherToposTheory.simplicialJoinStdIso_inr, ← Category.assoc, targetPoint_arrowShapeIso]
      exact ((stdSimplex.map_comp _ _).symm.trans ((congrArg stdSimplex.map a₂).trans
        (stdSimplex.map_comp _ _))).symm
    · rw [b₂, inr_arrowPointMap, a₃, Functor.map_comp]
      rfl
  have key' : (simplicialJoinAssocIso Δ[0] Δ[0] Δ[0]).inv ≫ arrowPointMap.{u} = pointArrowMap := by
    rw [Iso.inv_comp_eq, key]
  have h : (pointArrowInv.{u} ≫ (simplicialJoinAssocIso Δ[0] Δ[0] Δ[0]).inv) ≫ arrowPointMap = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (pointArrowInv ≫ ·) key').trans pointArrowInv_map)
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) arrowPointMap_inv.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ arrowPointInv) h).trans (Category.id_comp _))))

private theorem leftMappingSpaceTriangle_eq {f g : ArrowShape.{u} ⟶ C}
    (h : sourcePoint ≫ g = sourcePoint ≫ f)
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h)) :
    leftMappingSpaceTriangle t =
      compositionTriangle (t ≫ (precompositionFiberIso f g h).inv ≫ pullback.fst _ _) := by
  have h₂ := congrArg (fun k ↦ t ≫ (precompositionFiberIso f g h).inv ≫ k)
    (precompositionFiberIso_hom_fst f g h)
  simp only [Iso.inv_hom_id_assoc] at h₂
  have h₃ := leftMappingSpaceEdge_eq t
  rw [h₂, arrowCone, ← Iso.eq_inv_comp] at h₃
  have h₄ := coneVertexIso_homEquiv f (t ≫ (precompositionFiberIso f g h).inv ≫
    pullback.fst _ _ ≫ pullback.fst _ _)
  simp only [Category.assoc] at h₄
  rw [leftMappingSpaceTriangle, compositionTriangle, h₃,
    simplicialUndercategoryHomEquiv_naturality, ← pointArrowInv_assoc]
  simp only [Category.assoc]
  exact congrArg (fun k ↦ (simplicialJoinStdIso 0 1).inv ≫
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ arrowShapeIso.inv) ≫ k) h₄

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

include hf hg in
/-- *The comparison of the mapping spaces of an undercategory with the homotopy fibres of a
composition*, for edges `f` and `g` of `C` with a named source `p₀`. Here `C.op ≅ N(A)`, and `f` and
`g` are given by the arrows `u : b ⟶ c` and `w : a ⟶ c` of `A`. The property means: there is a map
`Θ₀` from the fibre of `q` over `w` to the homotopy fibre over `g` of the precomposition with `f`,
such that

- `Θ₀` is the comparison `IsPrecompositionComparison` for `k` and `q`, and
- `Θ` is homotopic to `Θ₀` followed by the isomorphism `precompositionFiberIso` with the mapping
  space from `f` to `g`. The last factor `eqToHom` replaces the source of `f` by `p₀`. -/
@[expose] def IsArrowComparison {p₀ : (Δ[0] : SSet.{u}) ⟶ C} (h₁ : sourcePoint ≫ arrowCone f = p₀)
    (h₂ : sourcePoint ≫ arrowCone g = p₀) {E : SSet.{u}} (k : (a ⟶[SSet.{u}] b) ⟶ E)
    (q : E ⟶ (a ⟶[SSet.{u}] c))
    (Θ : pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)) ⟶
      leftMappingSpace ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone f, h₁⟩)
        ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone g, h₂⟩)) : Prop :=
  ∃ Θ₀, IsPrecompositionComparison e hf w hg (h₂.trans h₁.symm) k q Θ₀ ∧
    toKanHomotopyCategory.map Θ = toKanHomotopyCategory.map
      (Θ₀ ≫ (precompositionFiberIso _ _ (h₂.trans h₁.symm)).hom ≫ eqToHom (by subst h₁; rfl))

theorem IsArrowComparison.unique [(simplicialNerveFunctor.obj A).Quasicategory]
    [(a ⟶[SSet.{u}] b).KanComplex] [(a ⟶[SSet.{u}] c).KanComplex] {p₀ : (Δ[0] : SSet.{u}) ⟶ C}
    {h₁ : sourcePoint ≫ arrowCone f = p₀} {h₂ : sourcePoint ≫ arrowCone g = p₀} {E : SSet.{u}}
    {k : (a ⟶[SSet.{u}] b) ⟶ E} {q : E ⟶ (a ⟶[SSet.{u}] c)} [Fibration q]
    (hk : categoricalEquivalences k)
    {Θ Θ' : pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)) ⟶
      leftMappingSpace ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone f, h₁⟩)
        ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone g, h₂⟩)}
    (H : IsArrowComparison e hf w hg h₁ h₂ k q Θ) (H' : IsArrowComparison e hf w hg h₁ h₂ k q Θ') :
    toKanHomotopyCategory.map Θ = toKanHomotopyCategory.map Θ' := by
  obtain ⟨D, hD, e₁⟩ := H
  obtain ⟨D', hD', e₂⟩ := H'
  exact e₁.trans ((toKanHomotopyCategory_map_comp_congr
    (hD.unique e hf w hg hk hD') _).trans e₂.symm)

/-- **Mapping spaces in an undercategory of a coherent nerve.** Let `C.op ≅ N(A)` for a simplicial
category `A` with Kan Homs, and let `f` and `g` be edges of `C` with the same source `x`, given by
the arrows `u : b ⟶ c` and `w : a ⟶ c` of `A`. Let `k : Hom(a, b) ⟶ E` be an equivalence and let
`q : E ⟶ Hom(a, c)` be a Kan fibration such that `k ≫ q` is the composition with `u`. The fibre of
`q` over `w` is equivalent to the mapping space from `f` to `g` in `C_{x/}`. If a point `P` of the
fibre goes to a map from `f` to `g` whose underlying edge of `C` is given by the arrow `v : a ⟶ b`,
then `P` and `k(v)` lie in the same path component of `E`.

Let `t` be a map from `f` to `g` over the edge of `v`. Its triangle has a homotopy from `w` to
`u ∘ v`. The point `P` goes to the path component of `t` if and only if `P` is joined with `k(v)` by
an edge of `E` over this homotopy. -/
theorem exists_equivalence_leftMappingSpace_undercategory [C.Quasicategory]
    [(simplicialNerveFunctor.obj A).Quasicategory] [(a ⟶[SSet.{u}] b).KanComplex]
    [(a ⟶[SSet.{u}] c).KanComplex] (h : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f)
    {E : SSet.{u}} {k : (a ⟶[SSet.{u}] b) ⟶ E} {q : E ⟶ (a ⟶[SSet.{u}] c)} [Fibration q]
    (hk : categoricalEquivalences k) (hkq : k ≫ q = enrichedHomPostcompose a u) :
    ∃ Θ : pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)) ⟶
        leftMappingSpace (sliceArrow (arrowCone f) (arrowCone f) rfl)
          (sliceArrow (arrowCone f) (arrowCone g) h),
      categoricalEquivalences Θ ∧
      (∀ (P : (Δ[0] : SSet.{u}) ⟶ pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)))
        (v : CoherentNerveEdge a b),
        opEdgeMap (leftMappingSpaceEdge (P ≫ Θ) ≫
            simplicialUndercategoryProjection (sourcePoint ≫ arrowCone f)) ≫ e.hom = v.val →
        toKanHomotopyCategory.map (P ≫ pullback.fst _ _) =
          toKanHomotopyCategory.map (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a b v) ≫ k)) ∧
      (∀ (P : (Δ[0] : SSet.{u}) ⟶ pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)))
        (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace (sliceArrow (arrowCone f) (arrowCone f) rfl)
          (sliceArrow (arrowCone f) (arrowCone g) h)) (v : CoherentNerveEdge a b)
        (G : (T).obj ⦋2⦌ ⟶ A) (h₀ : G.obj ⟨⟨0⟩⟩ = a) (h₂ : G.obj ⟨⟨2⟩⟩ = c),
        opEdgeMap (leftMappingSpaceEdge t ≫
            simplicialUndercategoryProjection (sourcePoint ≫ arrowCone f)) ≫ e.hom = v.val →
        SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (leftMappingSpaceTriangle t) ≫
          e.hom) = G →
        (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map t ↔
          PathOver q (triangleHomotopy G h₀ h₂) (P ≫ pullback.fst _ _)
            (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a b v) ≫ k))) ∧
      IsArrowComparison e hf w hg rfl h k q Θ := by
  obtain ⟨Θ, hΘ, H, H', H''⟩ := exists_equivalence_precompositionFiber e hf w hg h hk hkq
  refine ⟨Θ ≫ (precompositionFiberIso _ _ h).hom, categoricalEquivalences.comp_mem _ _ hΘ
    (categoricalEquivalences.of_isIso _), fun P v hv ↦ ?_, fun P t v G h₀ h₂ hv hG ↦ ?_,
    ⟨Θ, H'', congrArg toKanHomotopyCategory.map (congrArg (Θ ≫ ·)
      (Category.comp_id _).symm)⟩⟩
  swap
  · have h₃ := H' P (t ≫ (precompositionFiberIso (arrowCone f) (arrowCone g) h).inv)
      (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a b v)) (by
        refine Eq.trans (congrArg (fun m ↦ oppositePoint m ≫ (targetFiberOpIso e hf w hg).hom)
          (Category.assoc _ _ _)) ?_
        exact oppositePoint_undercategoryFiberOpIso e _ _ _
          (arrowCone_leftMappingSpaceEdge_projection h t).symm v hv)
    rw [leftMappingSpaceTriangle_eq, ← postcompositionTriangle_compositionSpaceOpIso e hf w hg]
      at hG
    have h₄ : triangleHomotopy G h₀ h₂ = postcompositionHomotopy (oppositePoint
        ((t ≫ (precompositionFiberIso (arrowCone f) (arrowCone g) h).inv) ≫ pullback.fst _ _) ≫
          (compositionSpaceOpIso e hf w hg).hom) := by
      subst hG
      exact congrArg (fun m ↦ postcompositionHomotopy
        (oppositePoint m ≫ (compositionSpaceOpIso e hf w hg).hom)) (Category.assoc _ _ _).symm
    rw [h₄, ← h₃, ← cancel_mono (toKanHomotopyCategory.map
      (precompositionFiberIso (arrowCone f) (arrowCone g) h).inv), ← Functor.map_comp,
      ← Functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine (H P _ (P ≫ Θ ≫ pullback.fst _ _ ≫ simplicialUndercategoryFiberRestrict (arrowCone f)
    targetPoint _) (oppositePoint_undercategoryFiberOpIso e _ _ _ ?_ v hv)).1 rfl
  rw [arrowCone_leftMappingSpaceEdge_projection]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The equivalence of `exists_equivalence_leftMappingSpace_undercategory` for a named source. -/
theorem exists_equivalence_leftMappingSpace_of_source_eq {p₀ : (Δ[0] : SSet.{u}) ⟶ C}
    (h₁ : sourcePoint ≫ arrowCone f = p₀) (h₂ : sourcePoint ≫ arrowCone g = p₀) {F E : SSet.{u}}
    {r : F ⟶ E} {k : CoherentNerveEdge a b → ((Δ[0] : SSet.{u}) ⟶ E)}
    {R : ((Δ[0] : SSet.{u}) ⟶ F) → CoherentNerveEdge a b → ∀ G : (T).obj ⦋2⦌ ⟶ A,
      G.obj ⟨⟨0⟩⟩ = a → G.obj ⟨⟨2⟩⟩ = c → Prop}
    {S : ∀ (p₀ : (Δ[0] : SSet.{u}) ⟶ C) (h₁ : sourcePoint ≫ arrowCone f = p₀)
      (h₂ : sourcePoint ≫ arrowCone g = p₀),
      (F ⟶ leftMappingSpace ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone f, h₁⟩)
        ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone g, h₂⟩)) → Prop}
    (H : ∃ Θ : F ⟶ leftMappingSpace (sliceArrow (arrowCone f) (arrowCone f) rfl)
          (sliceArrow (arrowCone f) (arrowCone g) (h₂.trans h₁.symm)),
      categoricalEquivalences Θ ∧ (∀ (P : (Δ[0] : SSet.{u}) ⟶ F) (v : CoherentNerveEdge a b),
        opEdgeMap (leftMappingSpaceEdge (P ≫ Θ) ≫
            simplicialUndercategoryProjection (sourcePoint ≫ arrowCone f)) ≫ e.hom = v.val →
        toKanHomotopyCategory.map (P ≫ r) = toKanHomotopyCategory.map (k v)) ∧
      (∀ (P : (Δ[0] : SSet.{u}) ⟶ F) (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace
          (sliceArrow (arrowCone f) (arrowCone f) rfl)
          (sliceArrow (arrowCone f) (arrowCone g) (h₂.trans h₁.symm))) (v : CoherentNerveEdge a b)
        (G : (T).obj ⦋2⦌ ⟶ A) (h₀ : G.obj ⟨⟨0⟩⟩ = a) (h₂ : G.obj ⟨⟨2⟩⟩ = c),
        opEdgeMap (leftMappingSpaceEdge t ≫
            simplicialUndercategoryProjection (sourcePoint ≫ arrowCone f)) ≫ e.hom = v.val →
        SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (leftMappingSpaceTriangle t) ≫
          e.hom) = G →
        (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map t ↔ R P v G h₀ h₂)) ∧
      S _ rfl (h₂.trans h₁.symm) Θ) :
    ∃ Θ : F ⟶ leftMappingSpace ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone f, h₁⟩)
          ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone g, h₂⟩),
      categoricalEquivalences Θ ∧ (∀ (P : (Δ[0] : SSet.{u}) ⟶ F) (v : CoherentNerveEdge a b),
        opEdgeMap (leftMappingSpaceEdge (P ≫ Θ) ≫ simplicialUndercategoryProjection p₀) ≫ e.hom =
          v.val →
        toKanHomotopyCategory.map (P ≫ r) = toKanHomotopyCategory.map (k v)) ∧
      (∀ (P : (Δ[0] : SSet.{u}) ⟶ F) (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace
          ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone f, h₁⟩)
          ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone g, h₂⟩))
        (v : CoherentNerveEdge a b)
        (G : (T).obj ⦋2⦌ ⟶ A) (h₀ : G.obj ⟨⟨0⟩⟩ = a) (h₂ : G.obj ⟨⟨2⟩⟩ = c),
        opEdgeMap (leftMappingSpaceEdge t ≫ simplicialUndercategoryProjection p₀) ≫ e.hom =
          v.val →
        SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (leftMappingSpaceTriangle t) ≫
          e.hom) = G →
        (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map t ↔ R P v G h₀ h₂)) ∧
      S p₀ h₁ h₂ Θ := by
  subst h₁
  exact H

/-! ### Triangles of a coherent nerve and of its opposite -/

variable {B : SmallSimplicialCategory.{u}}

private theorem yonedaEquiv_opFunctor_map {X : SSet.{u}} (x : X _⦋2⦌) :
    SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm x)) =
      SSet.opObjEquiv.symm x := by
  rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map, SSet.yonedaEquiv_symm_app]
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋2⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h, Equiv.apply_symm_apply, op_id]
  simp

private theorem yonedaEquiv_opposite (G : (T).obj ⦋2⦌ ⟶ B) :
    SSet.yonedaEquiv (((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (simplexOf G)) ≫
      (coherentNerveOpIso B).hom) =
      (NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u} (enrichedOppositeFunctor G) := by
  rw [SSet.yonedaEquiv_comp]
  refine (congrArg _ (yonedaEquiv_opFunctor_map (X := simplicialNerveFunctor.obj B) G)).trans ?_
  rfl

private theorem triangleHomotopy_reverse (G : (T).obj ⦋2⦌ ⟶ B) {x z : B}
    (hx : G.obj ⟨⟨0⟩⟩ = x) (hz : G.obj ⟨⟨2⟩⟩ = z) :
    triangleHomotopy (A := NativeCoherentOpposite.O B) (a := .op z) (c := .op x)
      ((NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u} (enrichedOppositeFunctor G))
      (congrArg Opposite.op hz) (congrArg Opposite.op hx) = triangleHomotopy G hx hz := by
  subst hx hz
  have h : middleEdge.{u} ≫ (NativeCoherentOpposite.revForward ⦋2⦌).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ =
      middleEdge := by
    apply SSet.hom_ext
    rintro ⟨⟨k⟩⟩
    apply ConcreteCategory.hom_ext
    intro y
    refine pathSet_ext fun l ↦ ?_
    ext ⟨t⟩
    fin_cases t
    · exact iff_of_true (left_mem_pathSet _ l) (left_mem_pathSet _ l)
    · constructor
      · rintro ⟨⟨s⟩, hs, h⟩
        have e : ∀ s : Fin 3, s.rev = 1 → s = 1 := by decide
        obtain rfl := e s (congrArg ULift.down h)
        exact hs
      · exact fun h ↦ ⟨⟨1⟩, h, rfl⟩
    · exact iff_of_true (right_mem_pathSet _ l) (right_mem_pathSet _ l)
  refine (congrArg (middleEdge ≫ ·) (Category.comp_id _)).trans (Eq.trans ?_
    (congrArg (middleEdge ≫ ·) (Category.comp_id _)).symm)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩) h)

end

end HigherToposTheory
