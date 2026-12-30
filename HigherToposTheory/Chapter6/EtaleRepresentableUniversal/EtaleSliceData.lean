module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.LTopSimplexTransport
public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import HigherToposTheory.Chapter5.UndercategoryMappingFiber
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.UndercategoryHomFibers
import all HigherToposTheory.Chapter5.UndercategoryTriangles
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.LTopSimplexTransport

/-!
# Concrete `LTop` vertices, edges, undercategory points, and arrow triangles for `etaleSliceFunctor`

For an ∞-topos `Z` in `SSet.{u + 1}`, this module extracts concrete `LTopStrict.{u}` objects
`etaleSliceObj hZ U`, inverse image functors `etaleSliceMap hZ f`, undercategory points
`etaleSliceUnderPoint hZ hΔ : LTopUnderPoint ...` (whose ambient 2-simplex is literally
`U₂(Δ) ≫ oppositeOfClassifier (etaleSliceFunctor hZ ≫ LTop.{u}.ι)`), and the degenerate arrow
prism `arrowSliceTriangle Δ : Δ[2] ⟶ (ihom Δ[1]).obj Z` lying over `Δ : Δ[2] ⟶ Z` under
`targetEval Z`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.UndercategoryMappingFiber
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Concrete `LTopStrict` extraction for `etaleSliceFunctor` -/

/-- The `LTopStrict.{u}` object underlying any vertex of `LTop.{u}`. -/
def lTopStrictOfVertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : LTopStrict.{u} :=
  simplicialNerveVertexEquiv LTopStrict.{u} (lTopNerveIso.{u}.inv.app (op ⦋0⦌) v)

@[simp]
theorem lTopVertex_lTopStrictOfVertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    lTopVertex (lTopStrictOfVertex v) = v := by
  dsimp only [lTopVertex, lTopStrictOfVertex, simplicialNerveVertex]
  rw [Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (congr_app lTopNerveIso.{u}.inv_hom_id (op ⦋0⦌)) v

/-- The concrete `LTopStrict.{u}` object assigned by `etaleSliceFunctor hZ` to `U : Z _⦋0⦌`. -/
def etaleSliceObj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) (U : Z _⦋0⦌) :
    LTopStrict.{u} :=
  lTopStrictOfVertex ((etaleSliceFunctor.{u} hZ).app (op ⦋0⦌)
    (SSet.opObjEquiv.symm (ULift.up U)))

@[simp]
theorem lTopVertex_etaleSliceObj {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (U : Z _⦋0⦌) :
    lTopVertex (etaleSliceObj hZ U) =
      (etaleSliceFunctor.{u} hZ).app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up U)) :=
  lTopVertex_lTopStrictOfVertex _

/-- Helper: lift an `n`-simplex `σ : Δ[n] ⟶ Z` to `Δ[n] ⟶ U₂ Z` via `uliftStdIso`. -/
@[expose] def liftSimplex {Z : SSet.{u + 1}} {n : ℕ} (σ : (Δ[n] : SSet.{u + 1}) ⟶ Z) :
    (Δ[n] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj Z :=
  (uliftStdIso.{u + 1, u + 2} ⦋n⦌).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map σ

theorem stdSimplex_δ_comp_liftSimplex {Z : SSet.{u + 1}} {n : ℕ} (k : Fin (n + 2))
    (σ : (Δ[n + 1] : SSet.{u + 1}) ⟶ Z) :
    stdSimplex.δ k ≫ liftSimplex σ = liftSimplex (stdSimplex.δ k ≫ σ) := by
  dsimp only [liftSimplex]
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
  rfl

private theorem stdSimplex_δ_comp_opIso_inv_one (k : Fin 2) :
    stdSimplex.δ k ≫ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ k.rev) := by
  have h := stdSimplex_opIso_inv_naturality.{u + 2} (SimplexCategory.δ k)
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ k) = SimplexCategory.δ k.rev := by
    ext i; simp [SimplexCategory.rev_map_apply, SimplexCategory.δ, Fin.succAbove_rev_left]
  rwa [hrev] at h

private theorem stdSimplex_δ_comp_opIso_inv_two (k : Fin 3) :
    stdSimplex.δ k ≫ (stdSimplex.opIso.{u + 2} ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ k.rev) := by
  have h := stdSimplex_opIso_inv_naturality.{u + 2} (SimplexCategory.δ k)
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ k) = SimplexCategory.δ k.rev := by
    ext i; simp [SimplexCategory.rev_map_apply, SimplexCategory.δ, Fin.succAbove_rev_left]
  rwa [hrev] at h

/-- The 1-simplex in `(U₂ Z)ᵒᵖ` opposite to a lifted edge `f : Z.Edge U V`. -/
def opLiftedEdgeMap {Z : SSet.{u + 1}} {U V : Z _⦋0⦌} (f : Z.Edge U V) :
    (Δ[1] : SSet.{u + 2}) ⟶ ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫
    SSet.opFunctor.map (liftSimplex (SSet.yonedaEquiv.symm f.edge))

theorem opLiftedEdgeMap_δ1 {Z : SSet.{u + 1}} {U V : Z _⦋0⦌} (f : Z.Edge U V) :
    stdSimplex.δ (1 : Fin 2) ≫ opLiftedEdgeMap f =
      SSet.const (SSet.opObjEquiv.symm (ULift.up V)) := by
  dsimp only [opLiftedEdgeMap]
  rw [← Category.assoc, stdSimplex_δ_comp_opIso_inv_one 1, Category.assoc, ← Functor.map_comp]
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ liftSimplex (SSet.yonedaEquiv.symm f.edge) =
      SSet.const (ULift.up V : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) _⦋0⦌) := by
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm V)) = ULift.up V
    rw [Equiv.apply_symm_apply]
  change (stdSimplex.opIso ⦋0⦌).inv ≫
    SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ liftSimplex (SSet.yonedaEquiv.symm f.edge)) = _
  rw [h0]
  apply SSet.yonedaEquiv.injective; rfl

theorem opLiftedEdgeMap_δ0 {Z : SSet.{u + 1}} {U V : Z _⦋0⦌} (f : Z.Edge U V) :
    stdSimplex.δ (0 : Fin 2) ≫ opLiftedEdgeMap f =
      SSet.const (SSet.opObjEquiv.symm (ULift.up U)) := by
  dsimp only [opLiftedEdgeMap]
  rw [← Category.assoc, stdSimplex_δ_comp_opIso_inv_one 0, Category.assoc, ← Functor.map_comp]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ liftSimplex (SSet.yonedaEquiv.symm f.edge) =
      SSet.const (ULift.up U : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) _⦋0⦌) := by
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm U)) = ULift.up U
    rw [Equiv.apply_symm_apply]
  change (stdSimplex.opIso ⦋0⦌).inv ≫
    SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ liftSimplex (SSet.yonedaEquiv.symm f.edge)) = _
  rw [h1]
  apply SSet.yonedaEquiv.injective; rfl

/-- The edge in `LTop.{u}` assigned by `etaleSliceFunctor hZ` to an edge `f : Z.Edge U V`. -/
def etaleSliceEdge {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {U V : Z _⦋0⦌} (f : Z.Edge U V) :
    (LTop.{u} : SSet.{u + 2}).Edge (lTopVertex (etaleSliceObj hZ V))
      (lTopVertex (etaleSliceObj hZ U)) :=
  SSet.Edge.mk (SSet.yonedaEquiv (opLiftedEdgeMap f ≫ etaleSliceFunctor.{u} hZ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, opLiftedEdgeMap_δ1, SSet.const_comp,
        SSet.yonedaEquiv_const, lTopVertex_etaleSliceObj])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, opLiftedEdgeMap_δ0, SSet.const_comp,
        SSet.yonedaEquiv_const, lTopVertex_etaleSliceObj])

theorem yonedaEquiv_symm_etaleSliceEdge {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {U V : Z _⦋0⦌} (f : Z.Edge U V) :
    SSet.yonedaEquiv.symm (etaleSliceEdge hZ f).edge =
      opLiftedEdgeMap f ≫ etaleSliceFunctor.{u} hZ :=
  Equiv.symm_apply_apply SSet.yonedaEquiv _

/-- The underlying inverse image functor `(etaleSliceObj hZ V) ⟶ (etaleSliceObj hZ U)` of
`etaleSliceEdge hZ f`. -/
def etaleSliceMap {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {U V : Z _⦋0⦌} (f : Z.Edge U V) :
    (etaleSliceObj hZ V).val.1 ⟶ (etaleSliceObj hZ U).val.1 :=
  lTopEdgeFunctor (etaleSliceEdge hZ f)

theorem isInverseImageFunctor_etaleSliceMap {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {U V : Z _⦋0⦌} (f : Z.Edge U V) :
    IsInverseImageFunctor (etaleSliceMap hZ f) :=
  isInverseImageFunctor_lTopEdgeFunctor (etaleSliceEdge hZ f)

@[simp]
theorem lTopEdge_etaleSliceMap {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {U V : Z _⦋0⦌} (f : Z.Edge U V) :
    lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f) = etaleSliceEdge hZ f :=
  lTopEdge_lTopEdgeFunctor (etaleSliceEdge hZ f)

/-! ### Section 2: Constructing `LTopUnderPoint` from a 2-simplex in `LTop` -/

/-- Construct a point `σ : LTopUnderPoint hp hφ` directly from a 2-simplex `Δ_L : Δ[2] ⟶ LTop.{u}`
whose faces `(δ₂, δ₀, δ₁)` are `(lTopEdge hp, lTopEdge hψ, lTopEdge hφ)`. -/
def lTopUnderPointOfTwoSimplex {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (Δ_L : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hp).edge)
    (_h₀ : stdSimplex.δ (0 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hψ).edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hφ).edge) :
    LTopUnderPoint hp hφ := by
  let x₀ : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := SSet.const (lTopVertex X)
  have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[1] ≫
      (simplicialJoinStdIso 0 1).hom ≫ Δ_L = x₀ := by
    rw [← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl]
    have h01 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
    rw [h01, Category.assoc, h₂, stdSimplex.δ_comp_yonedaEquiv_symm, (lTopEdge hp).src_eq,
      SSet.yonedaEquiv_symm_zero]
  let e : (Δ[1] : SSet.{u + 2}) ⟶ simplicialUndercategory x₀ :=
    (simplicialUndercategoryHomEquiv x₀ Δ[1]).symm ⟨(simplicialJoinStdIso 0 1).hom ≫ Δ_L, hInl⟩
  have hE1 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (undercategoryVertex (lTopEdge hp)) := by
    apply (simplicialUndercategoryHomEquiv x₀ Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [e]
    rw [Equiv.apply_symm_apply]
    have hJoin1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) := by
      have hNat := HigherToposTheory.simplicialJoinStdIso_naturality.{u + 2}
        (𝟙 (⦋0⦌ : SimplexCategory)) (SimplexCategory.δ (1 : Fin 2))
      have hEq : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (2 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [hEq, CategoryTheory.Functor.map_id stdSimplex.{u + 2} ⦋0⦌] at hNat
      exact hNat
    rw [← Category.assoc, hJoin1, Category.assoc, h₂]
    change arrowCone (SSet.yonedaEquiv.symm (lTopEdge hp).edge) =
      (simplicialUndercategoryHomEquiv x₀ Δ[0] (SSet.const (undercategoryVertex (lTopEdge hp)))).val
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
    exact (congrArg Subtype.val
      ((simplicialUndercategoryVertexEquiv x₀).apply_symm_apply
        ⟨arrowCone (SSet.yonedaEquiv.symm (lTopEdge hp).edge),
          sourcePoint_arrowCone_edge (lTopEdge hp)⟩)).symm
  have hE0 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (undercategoryVertex (lTopEdge hφ)) := by
    apply (simplicialUndercategoryHomEquiv x₀ Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [e]
    rw [Equiv.apply_symm_apply]
    have hJoin0 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
      have hNat := HigherToposTheory.simplicialJoinStdIso_naturality.{u + 2}
        (𝟙 (⦋0⦌ : SimplexCategory)) (SimplexCategory.δ (0 : Fin 2))
      have hEq : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
          SimplexCategory.δ (1 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [hEq, CategoryTheory.Functor.map_id stdSimplex.{u + 2} ⦋0⦌] at hNat
      exact hNat
    rw [← Category.assoc, hJoin0, Category.assoc, h₁]
    change arrowCone (SSet.yonedaEquiv.symm (lTopEdge hφ).edge) =
      (simplicialUndercategoryHomEquiv x₀ Δ[0] (SSet.const (undercategoryVertex (lTopEdge hφ)))).val
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
    exact (congrArg Subtype.val
      ((simplicialUndercategoryVertexEquiv x₀).apply_symm_apply
        ⟨arrowCone (SSet.yonedaEquiv.symm (lTopEdge hφ).edge),
          sourcePoint_arrowCone_edge (lTopEdge hφ)⟩)).symm
  refine (leftMappingSpaceHomEquiv (Δ[0] : SSet.{u + 2})
    (undercategoryVertex (lTopEdge hp)) (undercategoryVertex (lTopEdge hφ))).symm
    ⟨arrowShapeIso.hom ≫ e, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) sourcePoint_arrowShapeIso).trans hE1)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) targetPoint_arrowShapeIso).trans hE0)

theorem leftMappingSpaceTriangle_lTopUnderPointOfTwoSimplex {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (Δ_L : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hp).edge)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hψ).edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hφ).edge) :
    leftMappingSpaceTriangle (lTopUnderPointOfTwoSimplex Δ_L h₂ h₀ h₁) = Δ_L := by
  unfold leftMappingSpaceTriangle leftMappingSpaceEdge lTopUnderPointOfTwoSimplex
  rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

theorem lTopUnderPointOfTwoSimplex_hasFunctor {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (Δ_L : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hp).edge)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hψ).edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hφ).edge) :
    (lTopUnderPointOfTwoSimplex Δ_L h₂ h₀ h₁).HasFunctor hψ := by
  rw [LTopUnderPoint.hasFunctor_iff]
  have hInr : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
      leftMappingSpaceTriangle (lTopUnderPointOfTwoSimplex Δ_L h₂ h₀ h₁) =
      leftMappingSpaceEdge (lTopUnderPointOfTwoSimplex Δ_L h₂ h₀ h₁) ≫
        simplicialUndercategoryProjection _ := by
    unfold leftMappingSpaceTriangle
    have h : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
        (simplicialJoinStdIso 0 1).inv = simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[1] := by
      rw [← HigherToposTheory.simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [simplicialUndercategoryProjection_homEquiv, ← Category.assoc, h]
  rw [← hInr, leftMappingSpaceTriangle_lTopUnderPointOfTwoSimplex]
  have h0eq : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
      stdSimplex.δ (0 : Fin 3) := by
    congr 1; ext i; fin_cases i <;> rfl
  rw [h0eq, h₀]

/-- The 2-simplex in `LTop.{u}` obtained by applying `etaleSliceFunctor hZ` to the opposite of a
lifted 2-simplex `Δ : Δ[2] ⟶ Z`. -/
def etaleSliceTwoSimplex {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
  (stdSimplex.opIso ⦋2⦌).inv ≫
    SSet.opFunctor.map (liftSimplex Δ) ≫
    etaleSliceFunctor.{u} hZ

/-- The `LTopUnderPoint` obtained by applying `etaleSliceFunctor hZ` to a composition 2-simplex
`hΔ : g.CompStruct f w` in `Z` (`W ──g──▶ X ──f──▶ t`). -/
def etaleSliceUnderPoint {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {W X t : Z _⦋0⦌} {g : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ : g.CompStruct f w) :
    LTopUnderPoint (isInverseImageFunctor_etaleSliceMap hZ f)
      (isInverseImageFunctor_etaleSliceMap hZ w) :=
  lTopUnderPointOfTwoSimplex (hψ := isInverseImageFunctor_etaleSliceMap hZ g)
    (etaleSliceTwoSimplex hZ (SSet.yonedaEquiv.symm hΔ.simplex))
    (by
      rw [lTopEdge_etaleSliceMap, yonedaEquiv_symm_etaleSliceEdge]
      dsimp only [etaleSliceTwoSimplex, opLiftedEdgeMap]
      rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_opIso_inv_two 2, Category.assoc,
        Category.assoc, ← Functor.map_comp_assoc]
      have hFace : stdSimplex.δ (0 : Fin 3) ≫ liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) =
          liftSimplex (SSet.yonedaEquiv.symm f.edge) := by
        rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₀]
      change _ ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 3) ≫
        liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex)) ≫ _ = _
      rw [hFace, Category.assoc])
    (by
      rw [lTopEdge_etaleSliceMap, yonedaEquiv_symm_etaleSliceEdge]
      dsimp only [etaleSliceTwoSimplex, opLiftedEdgeMap]
      rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_opIso_inv_two 0, Category.assoc,
        Category.assoc, ← Functor.map_comp_assoc]
      have hFace : stdSimplex.δ (2 : Fin 3) ≫ liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) =
          liftSimplex (SSet.yonedaEquiv.symm g.edge) := by
        rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₂]
      change _ ≫ SSet.opFunctor.map (stdSimplex.δ (2 : Fin 3) ≫
        liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex)) ≫ _ = _
      rw [hFace, Category.assoc])
    (by
      rw [lTopEdge_etaleSliceMap, yonedaEquiv_symm_etaleSliceEdge]
      dsimp only [etaleSliceTwoSimplex, opLiftedEdgeMap]
      rw [← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_opIso_inv_two 1, Category.assoc,
        Category.assoc, ← Functor.map_comp_assoc]
      have hFace : stdSimplex.δ (1 : Fin 3) ≫ liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) =
          liftSimplex (SSet.yonedaEquiv.symm w.edge) := by
        rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₁]
      change _ ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 3) ≫
        liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex)) ≫ _ = _
      rw [hFace, Category.assoc])

theorem etaleSliceUnderPoint_hasFunctor {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {W X t : Z _⦋0⦌} {g : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ : g.CompStruct f w) :
    (etaleSliceUnderPoint hZ hΔ).HasFunctor (isInverseImageFunctor_etaleSliceMap hZ g) :=
  lTopUnderPointOfTwoSimplex_hasFunctor _ _ _ _

theorem lTopUnderPointAmbientSimplex_etaleSliceUnderPoint {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    {W X t : Z _⦋0⦌} {g : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ : g.CompStruct f w) :
    lTopUnderPointAmbientSimplex (etaleSliceUnderPoint hZ hΔ) =
      liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) ≫
        oppositeOfClassifier (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι) := by
  dsimp only [lTopUnderPointAmbientSimplex, etaleSliceUnderPoint]
  rw [leftMappingSpaceTriangle_lTopUnderPointOfTwoSimplex]
  dsimp only [etaleSliceTwoSimplex, oppositeOfClassifier]
  have hOpInv : (stdSimplex.opIso.{u + 2} ⦋2⦌).inv ≫
      SSet.opFunctor.map (stdSimplex.opIso.{u + 2} ⦋2⦌).inv =
      SSet.opFunctorCompOpFunctorIso.inv.app Δ[2] := by
    ext ⟨⟨n⟩⟩ x
    apply stdSimplex.ext; intro i
    change ((x : (Δ[2] : SSet.{u + 2}) _⦋n⦌) i.rev.rev).rev.rev = x i
    rw [Fin.rev_rev, Fin.rev_rev]
  have hNat := SSet.opFunctorCompOpFunctorIso.inv.naturality
    (liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex))
  change SSet.opFunctorCompOpFunctorIso.inv.app Δ[2] ≫
      SSet.opFunctor.map (SSet.opFunctor.map (liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex))) =
    liftSimplex (SSet.yonedaEquiv.symm hΔ.simplex) ≫
      SSet.opFunctorCompOpFunctorIso.inv.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) at hNat
  rw [Category.assoc, Category.assoc, Functor.map_comp, Functor.map_comp,
    ← Category.assoc ((stdSimplex.opIso ⦋2⦌).inv),
    ← Category.assoc ((stdSimplex.opIso ⦋2⦌).inv), hOpInv,
    ← Category.assoc (SSet.opFunctorCompOpFunctorIso.inv.app Δ[2]), hNat,
    Category.assoc, Category.assoc]

/-! ### Section 3: The degenerate arrow prism `arrowSliceTriangle` in `Fun(Δ¹, Z)` -/

/-- The monotone map `Δ[1] ⊗ Δ[2] ⟶ Δ[2]` sending `(0, b) ↦ min b 1` and `(1, b) ↦ b`. -/
def arrowSlicePrismMap : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ (Δ[2] : SSet.{u + 1}) where
  app d := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦ if stdSimplex.objEquiv p.1 i = 0 then min (stdSimplex.objEquiv p.2 i) 1
          else stdSimplex.objEquiv p.2 i,
         fun i j hij ↦ by
          have hb : stdSimplex.objEquiv p.2 i ≤ stdSimplex.objEquiv p.2 j :=
            (stdSimplex.objEquiv p.2).toOrderHom.monotone hij
          have ha : stdSimplex.objEquiv p.1 i ≤ stdSimplex.objEquiv p.1 j :=
            (stdSimplex.objEquiv p.1).toOrderHom.monotone hij
          by_cases h1 : stdSimplex.objEquiv p.1 i = 0 <;>
            by_cases h2 : stdSimplex.objEquiv p.1 j = 0 <;> simp only [h1, h2, ↓reduceIte]
          · exact min_le_min hb (le_refl _)
          · exact (min_le_left _ _).trans hb
          · exact False.elim (h1 (le_antisymm (ha.trans (le_of_eq h2)) (Fin.zero_le _)))
          · exact hb⟩)
  naturality _ _ f := by
    ext p
    apply stdSimplex.ext; intro i
    rfl

private theorem curry_comp_arrowEndpoint {A Z : SSet.{u + 1}}
    (g : (Δ[1] : SSet.{u + 1}) ⊗ A ⟶ Z) (k : Fin 2) :
    curry g ≫ arrowEndpoint Z k =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 A) ≫ g := by
  dsimp only [arrowEndpoint, evalAtVertex, leftCylinderEndpoint]
  rw [← Category.assoc]
  have hL : curry g ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm k))
        (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj Z)) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 A) ≫ ((Δ[1] : SSet.{u + 1}) ◁ curry g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp]
  rw [hL, Category.assoc, ← uncurry_eq, uncurry_curry]

/-- Given any 2-simplex `Δ : Δ[2] ⟶ Z` (`W ──g──▶ X ──f──▶ t`), the 2-simplex
`arrowSliceTriangle Δ : Δ[2] ⟶ Fun(Δ¹, Z)` sending `0 ↦ id_W`, `1 ↦ id_X`, `2 ↦ f`, lying over
`Δ` under `targetEval Z`. -/
def arrowSliceTriangle {Z : SSet.{u + 1}} (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z :=
  curry (arrowSlicePrismMap ≫ Δ)

theorem arrowSliceTriangle_targetEval {Z : SSet.{u + 1}} (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    arrowSliceTriangle Δ ≫ targetEval Z = Δ := by
  dsimp only [arrowSliceTriangle, targetEval]
  rw [curry_comp_arrowEndpoint, ← Category.assoc]
  have hId : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[2] : SSet.{u + 1})) ≫
      arrowSlicePrismMap = 𝟙 (Δ[2] : SSet.{u + 1}) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.ext; intro i
    change (if (1 : Fin 2) = 0 then min (stdSimplex.objEquiv x i) 1 else stdSimplex.objEquiv x i) =
      stdSimplex.objEquiv x i
    rfl
  rw [hId, Category.id_comp]

theorem arrowSliceTriangle_sourceEval {Z : SSet.{u + 1}} (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    arrowSliceTriangle Δ ≫ arrowEndpoint Z 0 =
      stdSimplex.map (SimplexCategory.Hom.mk ⟨![0, 1, 1], by decide⟩) ≫ Δ := by
  dsimp only [arrowSliceTriangle]
  rw [curry_comp_arrowEndpoint, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change (if (0 : Fin 2) = 0 then min (stdSimplex.objEquiv x i) 1 else stdSimplex.objEquiv x i) =
    (![0, 1, 1] : Fin 3 → Fin 3) (stdSimplex.objEquiv x i)
  have h : ∀ k : Fin 3, min k 1 = (![0, 1, 1] : Fin 3 → Fin 3) k := by decide
  simp only [↓reduceIte, h]

/-- The monotone map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(0, b) ↦ 0` and `(1, b) ↦ b`. -/
def arrowSliceDiagMap : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u + 1}) where
  app d := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦ if stdSimplex.objEquiv p.1 i = 0 then 0 else stdSimplex.objEquiv p.2 i,
         fun i j hij ↦ by
          have hb : stdSimplex.objEquiv p.2 i ≤ stdSimplex.objEquiv p.2 j :=
            (stdSimplex.objEquiv p.2).toOrderHom.monotone hij
          have ha : stdSimplex.objEquiv p.1 i ≤ stdSimplex.objEquiv p.1 j :=
            (stdSimplex.objEquiv p.1).toOrderHom.monotone hij
          by_cases h1 : stdSimplex.objEquiv p.1 i = 0 <;>
            by_cases h2 : stdSimplex.objEquiv p.1 j = 0 <;> simp only [h1, h2, ↓reduceIte]
          · exact le_refl _
          · exact Fin.zero_le _
          · exact False.elim (h1 (le_antisymm (ha.trans (le_of_eq h2)) (Fin.zero_le _)))
          · exact hb⟩)
  naturality _ _ f := by
    ext p; apply stdSimplex.ext; intro i; rfl

/-- The diagonal section edge `id_X ⟶ f` in `Fun(Δ¹, Z)` over `f : Δ[1] ⟶ Z`. -/
def arrowSliceDiagEdge {Z : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ Z) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z :=
  curry (arrowSliceDiagMap ≫ f)

theorem δ0_arrowSliceTriangle {Z : SSet.{u + 1}} (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    stdSimplex.δ (0 : Fin 3) ≫ arrowSliceTriangle Δ =
      arrowSliceDiagEdge (stdSimplex.δ (0 : Fin 3) ≫ Δ) := by
  dsimp only [arrowSliceTriangle, arrowSliceDiagEdge]
  rw [← curry_natural_left]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
  apply stdSimplex.ext; intro i
  change (if stdSimplex.objEquiv a i = 0 then
      min (Fin.succ (stdSimplex.objEquiv b i)) 1 else Fin.succ (stdSimplex.objEquiv b i)) =
    Fin.succ (if stdSimplex.objEquiv a i = 0 then 0 else stdSimplex.objEquiv b i)
  split_ifs
  · have : ∀ k : Fin 2, min (Fin.succ k) (1 : Fin 3) = 1 := by decide
    exact this _
  · rfl

theorem arrowSliceDiagEdge_targetEval {Z : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ Z) :
    arrowSliceDiagEdge f ≫ targetEval Z = f := by
  dsimp only [arrowSliceDiagEdge, targetEval]
  rw [curry_comp_arrowEndpoint, ← Category.assoc]
  have hId : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      arrowSliceDiagMap = 𝟙 (Δ[1] : SSet.{u + 1}) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.ext; intro i
    change (if (1 : Fin 2) = 0 then 0 else stdSimplex.objEquiv x i) = stdSimplex.objEquiv x i
    rfl
  rw [hId, Category.id_comp]

theorem vertex2_arrowSliceTriangle {Z : SSet.{u + 1}} (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ arrowSliceTriangle Δ =
      curry (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ stdSimplex.δ (0 : Fin 3) ≫ Δ) := by
  dsimp only [arrowSliceTriangle]
  rw [← curry_natural_left]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
  apply stdSimplex.ext; intro i
  change (if stdSimplex.objEquiv a i = 0 then min (2 : Fin 3) 1 else 2) =
    Fin.succ (stdSimplex.objEquiv a i)
  generalize stdSimplex.objEquiv a i = k
  fin_cases k <;> rfl

theorem vertex0_arrowSliceTriangle {Z : SSet.{u + 1}} (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ arrowSliceTriangle Δ =
      curry (snd (Δ[1] : SSet.{u + 1}) Δ[0] ≫
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ Δ) := by
  dsimp only [arrowSliceTriangle]
  rw [← curry_natural_left]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
  apply stdSimplex.ext; intro i
  change (if stdSimplex.objEquiv a i = 0 then min (0 : Fin 3) 1 else 0) = 0
  split_ifs <;> rfl

theorem vertex1_arrowSliceTriangle {Z : SSet.{u + 1}} (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ arrowSliceTriangle Δ =
      curry (snd (Δ[1] : SSet.{u + 1}) Δ[0] ≫
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ Δ) := by
  dsimp only [arrowSliceTriangle]
  rw [← curry_natural_left]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
  apply stdSimplex.ext; intro i
  change (if stdSimplex.objEquiv a i = 0 then min (1 : Fin 3) 1 else 1) = 1
  split_ifs <;> rfl

end

end HigherToposTheory.EtaleRepresentableUniversal
