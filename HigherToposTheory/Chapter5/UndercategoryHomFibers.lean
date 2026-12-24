module

public import HigherToposTheory.Chapter4.KanComplexOpposite
public import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
public import HigherToposTheory.Chapter5.PostcompositionFiberPoints
public import HigherToposTheory.Chapter5.UndercategoryFiberOpposite
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Mapping spaces of undercategories of a coherent nerve

Let `f : x ⟶ y` and `g : x ⟶ z` be edges of an ∞-category `C`. The mapping space from `f` to `g` in
the undercategory `C_{x/}` is a homotopy fibre over `g` of the composition with `f`. This module
proves this if `C.op` is the coherent nerve of a simplicial category `A` with Kan Homs. The homotopy
fibre is the fibre of any Kan fibration that replaces the composition map between the Homs of `A`.
The opposite is used because the comparison in `CoherentNerveHomFibers` concerns the
postcomposition. The module `UndercategoryNerveMappingSpaces` states the result without opposites.

- `precompositionFiberOpIso`: the homotopy fibre of the precomposition with `f` in `C` is opposite
  to the homotopy fibre of a postcomposition in the coherent nerve.
- `undercategoryVertex m`: the object of `C_{x/}` given by an edge `m` with source `x`.
- `leftMappingSpaceEdge t`: the edge given by a point `t` of a mapping space.
- `exists_equivalence_leftMappingSpace_undercategory`: the equivalence of the fibre with the mapping
  space of the undercategory, with its value on points.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
  hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv
    rightMappingSpace_kanComplex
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
        (oppositeJoinSwapIso Δ[0] Δ[0]).inv ≫ opFunctor.map arrowShapeIso.hom =
    (simplicialJoinStdIso 0 0).hom ≫ (stdSimplex.opIso ⦋1⦌).inv := by
  have h (i : Fin 2) : stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
    have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i)
    rwa [SimplexCategory.rev_map_δ] at h
  have h₁ : simplicialJoinInr _ _ ≫ (oppositeJoinSwapIso.{u} Δ[0] Δ[0]).inv =
      opFunctor.map (simplicialJoinInl Δ[0] Δ[0]) :=
    (Iso.eq_comp_inv _).2 (simplicialJoinOpIso_inl.{u} Δ[0] Δ[0]) |>.symm
  have h₂ : simplicialJoinInl _ _ ≫ (oppositeJoinSwapIso.{u} Δ[0] Δ[0]).inv =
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
    exact (coherentNerveVertexEquiv A).injective
      (w.property.1.trans (Equiv.apply_symm_apply _ _).symm)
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
    (h : sourcePoint ≫ g = sourcePoint ≫ f) :
    (simplicialUndercategoryHomEquiv (sourcePoint ≫ f) Δ[0]
      (SSet.const (sliceArrow f g h))).val = g := by
  rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow,
    Equiv.apply_symm_apply]

/-- A point of a fibre of an undercategory given by an edge `m` goes to the point of the right
mapping space given by the arrow of `m`. -/
theorem oppositePoint_undercategoryFiberOpIso {p : (Δ[0] : SSet.{u}) ⟶ C}
    {x : (Δ[0] : SSet.{u}) ⟶ C}
    {b' : A} (hp' : (stdSimplex.opIso ⦋0⦌).symm.hom ≫ opFunctor.map p ≫ e.hom = SSet.const (ν b'))
    (hx' : oppositePoint x ≫ e.hom = SSet.const (ν a))
    (z : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p x) {m : (Δ[1] : SSet.{u}) ⟶ C}
    (hm : (simplicialUndercategoryHomEquiv p Δ[0] (z ≫ pullback.fst _ _)).val = arrowCone m)
    (v : CoherentNerveEdge a b') (hv : opEdgeMap m ≫ e.hom = v.val) :
    oppositePoint z ≫ (undercategoryFiberOpIso (stdSimplex.opIso ⦋0⦌).symm e hp' hx').hom =
      SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a b' v) ≫ homToNerve a b' := by
  apply simplicialOvercategoryFiber_hom_ext
  have h₁ : SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a b' v) ≫ homToNerve a b' =
      SSet.yonedaEquiv.symm ((homToNerve a b').app (op ⦋0⦌) (coherentNerveEdgeEquiv a b' v)) :=
    SSet.yonedaEquiv.injective (by simp)
  have h₂ := rightMappingSpaceHomEquiv_vertex
    ((homToNerve a b').app (op ⦋0⦌) (coherentNerveEdgeEquiv a b' v))
  rw [rightMappingSpaceEdgeEquiv_homToNerve, Equiv.symm_apply_apply, ← hv] at h₂
  rw [rightMappingSpaceHomEquiv_val] at h₂
  rw [h₁]
  refine Eq.trans ?_ h₂.symm
  have h₃ := undercategoryFiberOpIso_homEquiv (stdSimplex.opIso ⦋0⦌).symm e hp' hx' z
  rw [hm] at h₃
  have h₄ := simplicialOvercategoryFiberHomEquiv_naturality (SSet.const (ν b')) (SSet.const (ν a))
    (stdSimplex.opIso ⦋0⦌).inv (opFunctor.map z ≫
      (undercategoryFiberOpIso (stdSimplex.opIso ⦋0⦌).symm e hp' hx').hom)
  rw [oppositePoint, Category.assoc]
  refine h₄.trans ((congrArg (simplicialJoinBifunctor.map _ ≫ ·) h₃).trans ?_)
  have h₅ : simplicialJoinBifunctor.map ((stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv) =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) := by
    rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  have h₆ : opFunctor.map (arrowCone m) = opFunctor.map arrowShapeIso.hom ≫ opFunctor.map m :=
    opFunctor.map_comp _ _
  rw [Iso.symm_hom, reassoc_of% h₅, h₆, opEdgeMap]
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans join_opIso_std)).trans (Category.assoc _ _ _)))

/-- The point given by `g` corresponds to the point given by `w`. -/
theorem originalPointStrict_sourceFiberOpIso
    (h : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f) :
    oppositePoint (originalPointStrict (arrowCone f) (arrowCone g) h) ≫
        (sourceFiberOpIso e hf w hg).hom =
      SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w) ≫ homToNerve a c :=
  oppositePoint_undercategoryFiberOpIso e _ _ _
    (by rw [originalPointStrict_fst, sliceArrow_homEquiv]) w hg

/-- The edge given by a point of a left mapping space. -/
def leftMappingSpaceEdge {X : SSet.{u}} {x y : X _⦋0⦌}
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace x y) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  arrowShapeIso.inv ≫ (leftMappingSpaceHomEquiv Δ[0] x y t).val

private theorem leftMappingSpaceEdge_eq {X : SSet.{u}} {x y : X _⦋0⦌}
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace x y) :
    arrowCone (leftMappingSpaceEdge t) = (simplicialUndercategoryHomEquiv (SSet.const x) Δ[0]
      (t ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).inv ≫
        pullback.fst _ _)).val := by
  refine (Iso.hom_inv_id_assoc arrowShapeIso _).trans ?_
  refine (leftMappingSpaceHomEquiv_standard_val x y 0 t).trans
    (Eq.trans ?_ (simplicialUndercategoryHomEquiv_stdSimplex_right _ ⦋0⦌ _).symm)
  have h : (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).inv ≫ pullback.fst _ _ ≫
      (simplicialUndercategoryIsoShared (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).hom =
      pullback.fst _ _ := by
    rw [← simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst]
    exact Iso.inv_hom_id_assoc _ _
  rw [← h]
  simp only [← Category.assoc]
  rw [SSet.yonedaEquiv_comp, simplicialUndercategoryIsoShared_hom_app_right]
  rfl

private theorem coneVertexIso_projection {K T : SSet.{u}}
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (s : T ⟶ simplicialUndercategory f) :
    (simplicialUndercategoryHomEquiv _ T (s ≫ (simplicialUndercategoryConeVertexIso f).hom)).val ≫
        simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ f) =
      simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 T) ≫
        (simplicialUndercategoryHomEquiv f T s).val := by
  let U := simplicialUndercategory f
  have h₁ : simplicialJoinInr K (simplicialJoin Δ[0] U) ≫ (joinAssoc K Δ[0] U).inv =
      simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 U) := by
    rw [Iso.comp_inv_eq]
    exact (mapInr_joinAssoc K Δ[0] U).symm
  have h₂ : (simplicialUndercategoryHomEquiv _ U (simplicialUndercategoryConeVertexIso f).hom).val ≫
      simplicialUndercategoryProjection (simplicialJoinInl K Δ[0] ≫ f) =
      simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 U) ≫
        (simplicialUndercategoryHomEquiv f U (𝟙 U)).val := by
    rw [simplicialUndercategoryProjection_homEquiv]
    refine Eq.trans (congrArg (simplicialJoinInr K (simplicialJoin Δ[0] U) ≫ ·)
      (?_ : _ = (joinAssoc K Δ[0] U).inv ≫ (simplicialUndercategoryHomEquiv f U (𝟙 U)).val))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁))
    simp only [simplicialUndercategoryConeVertexIso]
    let P : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ f) :=
      SSet.const ((simplicialUndercategoryVertexEquiv _).symm ⟨f, rfl⟩)
    exact (congrArg (fun k : { k : simplicialJoin Δ[0] U ⟶ _ // simplicialJoinInl Δ[0] U ≫ k = P } ↦
      (simplicialUndercategoryHomEquiv _ (simplicialJoin Δ[0] U) k.val).val)
      ((simplicialUndercategoryHomEquiv P U).apply_symm_apply _)).trans (congrArg Subtype.val
        ((simplicialUndercategoryHomEquiv _ (simplicialJoin Δ[0] U)).apply_symm_apply _))
  rw [simplicialUndercategoryHomEquiv_naturality, Category.assoc, h₂,
    ← Functor.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id]
  have h₃ := simplicialUndercategoryHomEquiv_naturality f s (𝟙 U)
  rw [Category.comp_id] at h₃
  rw [h₃, ← Functor.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id]

/-- The projection of the edge given by a point of a mapping space of the undercategory. It is the
restriction of the corresponding composition triangle to the target of `f`. -/
theorem arrowCone_leftMappingSpaceEdge_projection {f g : ArrowShape.{u} ⟶ C}
    (h : sourcePoint ≫ g = sourcePoint ≫ f)
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g h)) :
    arrowCone (leftMappingSpaceEdge t ≫ simplicialUndercategoryProjection (sourcePoint ≫ f)) =
      (simplicialUndercategoryHomEquiv (targetPoint ≫ f) Δ[0]
        ((t ≫ (precompositionFiberIso f g h).inv ≫ pullback.fst _ _ ≫
          simplicialUndercategoryFiberRestrict f targetPoint _) ≫ pullback.fst _ _)).val := by
  have h₁ := compositionSpace_restrict_homEquiv f (targetPoint ≫ g) targetPoint
    (t ≫ (precompositionFiberIso f g h).inv ≫ pullback.fst _ _)
  simp only [Category.assoc] at h₁ ⊢
  rw [h₁]
  have h₂ := congrArg (fun k ↦ t ≫ (precompositionFiberIso f g h).inv ≫ k)
    (precompositionFiberIso_hom_fst f g h)
  simp only [Iso.inv_hom_id_assoc] at h₂
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (leftMappingSpaceEdge_eq t)).trans ?_)
  rw [h₂]
  have h₃ := coneVertexIso_projection f (t ≫ (precompositionFiberIso f g h).inv ≫
    pullback.fst _ _ ≫ pullback.fst _ _)
  simp only [Category.assoc] at h₃
  exact h₃

private def pullbackPostIso {A B P Q : SSet.{u}} (a : A ⟶ P) (b : B ⟶ P) (i : P ≅ Q) :
    pullback (a ≫ i.hom) (b ≫ i.hom) ≅ pullback a b :=
  asIso (pullback.map _ _ a b (𝟙 _) (𝟙 _) i.inv (by simp) (by simp))

private theorem pullbackPostIso_hom_fst {A B P Q : SSet.{u}} (a : A ⟶ P) (b : B ⟶ P) (i : P ≅ Q) :
    (pullbackPostIso a b i).hom ≫ pullback.fst a b = pullback.fst _ _ := by
  rw [pullbackPostIso, asIso_hom, pullback.map, pullback.lift_fst, Category.comp_id]

private theorem mapIso_trans_fst {A B D X Y : SSet.{u}} {i : A ≅ B} {p : B ⟶ D} {p' : A ⟶ D}
    (h : i.hom ≫ p = p') {j : B.op ⟶ X} {q : X ⟶ Y} {t : D.op ⟶ Y}
    (h' : j ≫ q = opFunctor.map p ≫ t) :
    (opFunctor.mapIso i).hom ≫ j ≫ q = opFunctor.map p' ≫ t := by
  rw [h', Functor.mapIso_hom, ← Functor.map_comp_assoc, h]

/-- The homotopy fibre of the precomposition with `f` over `g` is opposite to the homotopy fibre of
the postcomposition with `u` over `w`. -/
def precompositionFiberOpIso (h : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f) :
    (PrecompositionFiber (arrowCone f) (arrowCone g) h).op ≅ pullback (postcompositionTarget a u)
      (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w) ≫ homToNerve a c) :=
  opFunctor.mapIso (pullbackPostIso _ _ _) ≪≫ oppositeSpatialFiberIso _ _ ≪≫
    asIso (pullback.map _ _ _ _ (compositionSpaceOpIso e hf w hg).hom (𝟙 _)
      (sourceFiberOpIso e hf w hg).hom (compositionSpaceOpIso_target e hf w hg).symm
      ((originalPointStrict_sourceFiberOpIso e hf w hg h).trans (Category.id_comp _).symm))

theorem precompositionFiberOpIso_hom_fst
    (h : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f) :
    (precompositionFiberOpIso e hf w hg h).hom ≫ pullback.fst _ _ =
      opFunctor.map (pullback.fst _ _) ≫ (compositionSpaceOpIso e hf w hg).hom := by
  rw [precompositionFiberOpIso, Iso.trans_hom, Iso.trans_hom, Category.assoc]
  refine mapIso_trans_fst (pullbackPostIso_hom_fst _ _ _) ?_
  rw [Category.assoc, asIso_hom, pullback.map, pullback.lift_fst,
    oppositeSpatialFiberIso_hom_fst_assoc]

private theorem kanComplex_fibre {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (z : (Δ[0] : SSet.{u}) ⟶ Y) : (pullback p z).KanComplex := by
  have := kanComplex_point.{u}
  have := kanFibration_pullback_snd p z
  exact isFibrant_of_fibration (pullback.snd p z)

theorem oppositePoint_comp {K L : SSet.{u}} (y : (Δ[0] : SSet.{u}) ⟶ K) (f : K ⟶ L) :
    oppositePoint (y ≫ f) = oppositePoint y ≫ opFunctor.map f := by
  rw [oppositePoint, oppositePoint, Functor.map_comp, Category.assoc]

private theorem exists_eq_oppositePoint {K : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ K.op) :
    ∃ y : (Δ[0] : SSet.{u}) ⟶ K, oppositePoint y = z := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  refine ⟨opFunctor.preimage ((stdSimplex.opIso ⦋0⦌).hom ≫ z), ?_⟩
  rw [oppositePoint, Functor.map_preimage, Iso.inv_hom_id_assoc]

private theorem map_oppositePoint_eq_iff {K : SSet.{u}} (y z : (Δ[0] : SSet.{u}) ⟶ K) :
    toKanHomotopyCategory.map (oppositePoint y) = toKanHomotopyCategory.map (oppositePoint z) ↔
      toKanHomotopyCategory.map y = toKanHomotopyCategory.map z := by
  rw [← cancel_mono (oppositeKanIso.hom.app K), oppositePoint, oppositePoint,
    map_opPoint_oppositeKanIso, map_opPoint_oppositeKanIso]

/-- **Mapping spaces in an undercategory of a coherent nerve.** Let `C.op ≅ N(A)` for a simplicial
category `A` with Kan Homs, and let `f` and `g` be edges of `C` with the same source, given by the
arrows `u : b ⟶ c` and `w : a ⟶ c` of `A`. Let `k : Hom(a, b) ⟶ E` be an equivalence and let
`q : E ⟶ Hom(a, c)` be a Kan fibration such that `k ≫ q` is the composition with `u`. There is an
equivalence `Θ` from the fibre of `q` over `w` to the homotopy fibre of the precomposition with `f`
over `g`. For a point `P` of the fibre of `q` and an arrow `v : a ⟶ b`, the point `Θ(P)` lies
over the edge of `v`, up to homotopy, if and only if `P` lies over `k(v)`, up to homotopy.

A point `y` of the homotopy fibre over the edge of `v` is a triangle with edges `f`, `v` and `g`, so
it has a homotopy from `w` to `u ∘ v`. The points `Θ(P)` and `y` lie in the same path component if
and only if `P` is joined with `k(v)` by an edge of `E` over this homotopy. -/
theorem exists_equivalence_precompositionFiber [C.Quasicategory]
    [(simplicialNerveFunctor.obj A).Quasicategory] [(a ⟶[SSet.{u}] b).KanComplex]
    [(a ⟶[SSet.{u}] c).KanComplex] (h : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f)
    {E : SSet.{u}} {k : (a ⟶[SSet.{u}] b) ⟶ E} {q : E ⟶ (a ⟶[SSet.{u}] c)} [Fibration q]
    (hk : categoricalEquivalences k) (hkq : k ≫ q = enrichedHomPostcompose a u) :
    ∃ Θ : pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)) ⟶
        PrecompositionFiber (arrowCone f) (arrowCone g) h,
      categoricalEquivalences Θ ∧
      (∀ (P : (Δ[0] : SSet.{u}) ⟶ pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)))
        (v : (Δ[0] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b))
        (μ : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber (targetPoint ≫ arrowCone f)
          (targetPoint ≫ arrowCone g)),
        oppositePoint μ ≫ (targetFiberOpIso e hf w hg).hom = v ≫ homToNerve a b →
        (toKanHomotopyCategory.map (P ≫ Θ ≫ pullback.fst _ _ ≫
            simplicialUndercategoryFiberRestrict (arrowCone f) targetPoint _) =
          toKanHomotopyCategory.map μ ↔
        toKanHomotopyCategory.map (P ≫ pullback.fst _ _) = toKanHomotopyCategory.map (v ≫ k))) ∧
      ∀ (P : (Δ[0] : SSet.{u}) ⟶ pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)))
        (y : (Δ[0] : SSet.{u}) ⟶ PrecompositionFiber (arrowCone f) (arrowCone g) h)
        (v : (Δ[0] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b)),
        oppositePoint (y ≫ pullback.fst _ _ ≫ simplicialUndercategoryFiberRestrict (arrowCone f)
          targetPoint _) ≫ (targetFiberOpIso e hf w hg).hom = v ≫ homToNerve a b →
        (toKanHomotopyCategory.map (P ≫ Θ) = toKanHomotopyCategory.map y ↔
          PathOver q (postcompositionHomotopy (oppositePoint (y ≫ pullback.fst _ _) ≫
            (compositionSpaceOpIso e hf w hg).hom)) (P ≫ pullback.fst _ _) (v ≫ k)) := by
  obtain ⟨d, D, hd, hdt, hds, hD, hDf, hDt⟩ := exists_equivalence_postcompositionFiber a u hk hkq
    (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w))
  let F := PrecompositionFiber (arrowCone f) (arrowCone g) h
  let I := precompositionFiberOpIso e hf w hg h
  have := fibration_precompositionMap (arrowCone f) (targetPoint ≫ arrowCone g)
  have := fibration_postcompositionTarget a u
  have : F.KanComplex := kanComplex_fibre _ _
  have := kanComplex_fibre (postcompositionTarget a u)
    (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w) ≫ homToNerve a c)
  have : F.op.KanComplex := isFibrant_of_fibration I.hom
  have : (pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w))).KanComplex :=
    kanComplex_fibre _ _
  obtain ⟨δ, hδ, hδ'⟩ := exists_op_homotopyEquivalence F
  have hδ₂ : categoricalEquivalences δ :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hδ
  refine ⟨D ≫ I.inv ≫ δ, categoricalEquivalences.comp_mem _ _ hD
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hδ₂), ?_, ?_⟩
  swap
  · intro P y v hv
    obtain ⟨z, hz⟩ := exists_eq_oppositePoint (P ≫ D ≫ I.inv)
    have h₁ : toKanHomotopyCategory.map (P ≫ D ≫ I.inv ≫ δ) = toKanHomotopyCategory.map z := by
      rw [← map_opPoint_oppositeKanIso z, ← hδ', ← Functor.map_comp]
      change _ = toKanHomotopyCategory.map (oppositePoint z ≫ δ)
      rw [hz]
      simp only [Category.assoc]
    have h₂ : (oppositePoint y ≫ I.hom) ≫ pullback.fst _ _ =
        oppositePoint (y ≫ pullback.fst _ _) ≫ (compositionSpaceOpIso e hf w hg).hom :=
      (Category.assoc _ _ _).trans ((congrArg (oppositePoint y ≫ ·)
        (precompositionFiberOpIso_hom_fst e hf w hg h)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (oppositePoint_comp y _).symm)))
    have h₃ := hDt P (oppositePoint y ≫ I.hom) v (by
      rw [h₂, ← hv]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (compositionSpaceOpIso_source e hf w hg)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) ((oppositePoint_comp _ _).symm.trans
            (congrArg oppositePoint (Category.assoc _ _ _)))))))
    rw [h₂] at h₃
    rw [← h₃, h₁, ← map_oppositePoint_eq_iff, hz,
      ← cancel_mono (toKanHomotopyCategory.map I.hom), ← Functor.map_comp, ← Functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  intro P v μ hμ
  obtain ⟨z, hz⟩ := exists_eq_oppositePoint (P ≫ D ≫ I.inv)
  let r := simplicialUndercategoryFiberRestrict (arrowCone f) targetPoint
    (targetPoint ≫ arrowCone g)
  have h₁ : toKanHomotopyCategory.map (P ≫ D ≫ I.inv ≫ δ) = toKanHomotopyCategory.map z := by
    rw [← map_opPoint_oppositeKanIso z, ← hδ', ← Functor.map_comp]
    change _ = toKanHomotopyCategory.map (oppositePoint z ≫ δ)
    rw [hz]
    simp only [Category.assoc]
  have h₂ : toKanHomotopyCategory.map (P ≫ (D ≫ I.inv ≫ δ) ≫ pullback.fst _ _ ≫ r) =
      toKanHomotopyCategory.map (z ≫ pullback.fst _ _ ≫ r) := by
    rw [← Category.assoc, Functor.map_comp, h₁, ← Functor.map_comp]
  have h₃ : oppositePoint (z ≫ pullback.fst _ _ ≫ r) ≫ (targetFiberOpIso e hf w hg).hom =
      P ≫ pullback.fst _ _ ≫ d ≫ postcompositionSource a u := by
    have hz' : oppositePoint z ≫ opFunctor.map (pullback.fst _ _) ≫
        (compositionSpaceOpIso e hf w hg).hom = P ≫ pullback.fst _ _ ≫ d := by
      rw [← precompositionFiberOpIso_hom_fst, hz, ← hDf]
      simp only [Category.assoc, I, Iso.inv_hom_id_assoc]
    rw [oppositePoint, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      Category.assoc, ← compositionSpaceOpIso_source]
    have := congrArg (· ≫ postcompositionSource a u) hz'
    simpa only [oppositePoint, Category.assoc] using this
  have : E.KanComplex := isFibrant_of_fibration q
  have : (HigherToposTheory.rightMappingSpace (coherentNerveVertex a)
      (coherentNerveVertex b)).KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  have : IsIso (toKanHomotopyCategory.map (d ≫ postcompositionSource a u)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
        (categoricalEquivalences.comp_mem _ _ hd
          (categoricalEquivalences_postcompositionSource a u)))
  have h₄ : toKanHomotopyCategory.map (v ≫ k ≫ d ≫ postcompositionSource a u) =
      toKanHomotopyCategory.map (v ≫ homToNerve a b) := by
    rw [Functor.map_comp, hds, ← Functor.map_comp]
  rw [h₂, ← map_oppositePoint_eq_iff,
    ← cancel_mono (toKanHomotopyCategory.map (targetFiberOpIso e hf w hg).hom), ← Functor.map_comp,
    ← Functor.map_comp, h₃, hμ, ← cancel_mono (toKanHomotopyCategory.map
      (d ≫ postcompositionSource a u)), ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    Category.assoc, h₄]

include hf hg in
/-- **Mapping spaces in an undercategory of a coherent nerve.** Let `C.op ≅ N(A)` for a simplicial
category `A` with Kan Homs, and let `f` and `g` be edges of `C` with the same source `x`, given by
the arrows `u : b ⟶ c` and `w : a ⟶ c` of `A`. Let `k : Hom(a, b) ⟶ E` be an equivalence and let
`q : E ⟶ Hom(a, c)` be a Kan fibration such that `k ≫ q` is the composition with `u`. The fibre of
`q` over `w` is equivalent to the mapping space from `f` to `g` in `C_{x/}`. If a point `P` of the
fibre goes to a map from `f` to `g` whose underlying edge of `C` is given by the arrow `v : a ⟶ b`,
then `P` and `k(v)` lie in the same path component of `E`. -/
theorem exists_equivalence_leftMappingSpace_undercategory [C.Quasicategory]
    [(simplicialNerveFunctor.obj A).Quasicategory] [(a ⟶[SSet.{u}] b).KanComplex]
    [(a ⟶[SSet.{u}] c).KanComplex] (h : sourcePoint ≫ arrowCone g = sourcePoint ≫ arrowCone f)
    {E : SSet.{u}} {k : (a ⟶[SSet.{u}] b) ⟶ E} {q : E ⟶ (a ⟶[SSet.{u}] c)} [Fibration q]
    (hk : categoricalEquivalences k) (hkq : k ≫ q = enrichedHomPostcompose a u) :
    ∃ Θ : pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)) ⟶
        leftMappingSpace (sliceArrow (arrowCone f) (arrowCone f) rfl)
          (sliceArrow (arrowCone f) (arrowCone g) h),
      categoricalEquivalences Θ ∧
      ∀ (P : (Δ[0] : SSet.{u}) ⟶ pullback q (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a c w)))
        (v : CoherentNerveEdge a b),
        opEdgeMap (leftMappingSpaceEdge (P ≫ Θ) ≫
            simplicialUndercategoryProjection (sourcePoint ≫ arrowCone f)) ≫ e.hom = v.val →
        toKanHomotopyCategory.map (P ≫ pullback.fst _ _) =
          toKanHomotopyCategory.map (SSet.yonedaEquiv.symm (coherentNerveEdgeEquiv a b v) ≫ k) := by
  obtain ⟨Θ, hΘ, H, -⟩ := exists_equivalence_precompositionFiber e hf w hg h hk hkq
  refine ⟨Θ ≫ (precompositionFiberIso _ _ h).hom, categoricalEquivalences.comp_mem _ _ hΘ
    (categoricalEquivalences.of_isIso _), fun P v hv ↦ ?_⟩
  refine (H P _ (P ≫ Θ ≫ pullback.fst _ _ ≫ simplicialUndercategoryFiberRestrict (arrowCone f)
    targetPoint _) (oppositePoint_undercategoryFiberOpIso e _ _ _ ?_ v hv)).1 rfl
  rw [arrowCone_leftMappingSpaceEdge_projection]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem sourcePoint_arrowCone_edge {X : SSet.{u}} {x y : X _⦋0⦌} (m : Edge x y) :
    sourcePoint ≫ arrowCone (SSet.yonedaEquiv.symm m.edge) = SSet.const x := by
  rw [arrowCone, sourcePoint_arrowShapeIso_assoc, m.δ_one_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero]

/-- The object of the undercategory `C_{x/}` given by an edge with source `x`. -/
@[expose] def undercategoryVertex {X : SSet.{u}} {x y : X _⦋0⦌} (m : Edge x y) :
    (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv _).symm ⟨arrowCone (SSet.yonedaEquiv.symm m.edge),
    (sourcePoint_arrowCone_edge m)⟩

/-- The object of `C_{x/}` given by an edge from `x` to `y` lies over `y`. -/
theorem simplicialUndercategoryProjection_undercategoryVertex {X : SSet.{u}} {x y : X _⦋0⦌}
    (m : Edge x y) : (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app
      (op ⦋0⦌) (undercategoryVertex m) = y := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
    ← simplicialUndercategoryVertexEquiv_apply_val, undercategoryVertex, Equiv.apply_symm_apply]
  change targetPoint ≫ arrowCone (SSet.yonedaEquiv.symm m.edge) = _
  rw [arrowCone, targetPoint_arrowShapeIso_assoc, m.δ_zero_yonedaEquiv_symm]

/-- The source of the edge of a point of `Hom^L(x, y)` is `x`. -/
theorem stdSimplex_δ_one_leftMappingSpaceEdge {X : SSet.{u}} {x y : X _⦋0⦌}
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace x y) :
    stdSimplex.δ (1 : Fin 2) ≫ leftMappingSpaceEdge t = SSet.const x := by
  refine (congrArg (· ≫ leftMappingSpaceEdge t) sourcePoint_arrowShapeIso.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (sourcePoint ≫ ·) (Iso.hom_inv_id_assoc arrowShapeIso _)).trans
    (leftMappingSpaceHomEquiv Δ[0] x y t).property.1

/-- The target of the edge of a point of `Hom^L(x, y)` is `y`. -/
theorem stdSimplex_δ_zero_leftMappingSpaceEdge {X : SSet.{u}} {x y : X _⦋0⦌}
    (t : (Δ[0] : SSet.{u}) ⟶ leftMappingSpace x y) :
    stdSimplex.δ (0 : Fin 2) ≫ leftMappingSpaceEdge t = SSet.const y := by
  refine (congrArg (· ≫ leftMappingSpaceEdge t) targetPoint_arrowShapeIso.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (targetPoint ≫ ·) (Iso.hom_inv_id_assoc arrowShapeIso _)).trans
    (leftMappingSpaceHomEquiv Δ[0] x y t).property.2

/-- The equivalence of `exists_equivalence_leftMappingSpace_undercategory` for a named source. -/
theorem exists_equivalence_leftMappingSpace_of_source_eq {p₀ : (Δ[0] : SSet.{u}) ⟶ C}
    (h₁ : sourcePoint ≫ arrowCone f = p₀) (h₂ : sourcePoint ≫ arrowCone g = p₀) {F E : SSet.{u}}
    {r : F ⟶ E} {k : CoherentNerveEdge a b → ((Δ[0] : SSet.{u}) ⟶ E)}
    (H : ∃ Θ : F ⟶ leftMappingSpace (sliceArrow (arrowCone f) (arrowCone f) rfl)
          (sliceArrow (arrowCone f) (arrowCone g) (h₂.trans h₁.symm)),
      categoricalEquivalences Θ ∧ ∀ (P : (Δ[0] : SSet.{u}) ⟶ F) (v : CoherentNerveEdge a b),
        opEdgeMap (leftMappingSpaceEdge (P ≫ Θ) ≫
            simplicialUndercategoryProjection (sourcePoint ≫ arrowCone f)) ≫ e.hom = v.val →
        toKanHomotopyCategory.map (P ≫ r) = toKanHomotopyCategory.map (k v)) :
    ∃ Θ : F ⟶ leftMappingSpace ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone f, h₁⟩)
          ((simplicialUndercategoryVertexEquiv p₀).symm ⟨arrowCone g, h₂⟩),
      categoricalEquivalences Θ ∧ ∀ (P : (Δ[0] : SSet.{u}) ⟶ F) (v : CoherentNerveEdge a b),
        opEdgeMap (leftMappingSpaceEdge (P ≫ Θ) ≫ simplicialUndercategoryProjection p₀) ≫ e.hom =
          v.val →
        toKanHomotopyCategory.map (P ≫ r) = toKanHomotopyCategory.map (k v) := by
  subst h₁
  exact H

end

end HigherToposTheory
