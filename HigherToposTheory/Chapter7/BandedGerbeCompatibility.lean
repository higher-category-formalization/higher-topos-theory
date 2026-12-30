module

public import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
public import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
public import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos

import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import all HigherToposTheory.Chapter6.SliceProducts
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces

/-!
# Discharging banding compatibility for HTT Lemma 7.2.2.24

This module discharges the banding-compatibility obligations (`classifyingIso_g`,
`inducedSliceEnd`, `pullback_compat`) packaged in
`HigherToposTheory.BandedGerbeMappingSpaces.BandedGerbeEMInput` from first principles in any
`∞`-topos `X`, reducing [HTT Lemma 7.2.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=750)
(April 9, 2017, printed pp. 732–733) to the Eilenberg–MacLane equivalence of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746)
(printed p. 728) together with the `fiberIso` / `fiberIso_isMonHom` / `fiberIso_naturality`
compatibility data against this module's sphere-homotopy maps (`PureProp72212Input`, for which an
adapter from a standalone Proposition 7.2.2.12 formalization is still needed):

1. **Section 1 (`ConstantSlicePullbacks`)** — unconditional slice pullback lemmas:
   - `isTruncatedObject_functor`: slice pullback preserves `k`-truncated objects in any
     quasicategory;
   - `preservesFiniteProducts_slicePullbackFibreFunctor`: for a final base vertex `t`, the fibre
     functor `P.functor ≫ π_t : h(X_{/y}) ⥤ hX` preserves finite products;
   - `pullbackConstantSliceMap`: canonical comparison `f^*(y × A) ⟶ z × A` over `z`;
   - `pullbackConstantSliceAtFinalIso`: canonical isomorphism `u^*(y × A) ≅ A` in `hX` for any
     point `u : 1_X ⟶ y`;
   - `constantSliceGrpObj` and `isMonHom_pullbackConstantSliceAtFinalIso`: canonical group object
     structure on `y × A` in `h(X_{/y})` induced by a group object `A` in `hX`, and proof that
     `u^*(y × A) ≅ A` is a group isomorphism.
2. **Section 2 (`SphereHomotopyGroupFunctoriality`)** — unconditional functoriality of sphere
   homotopy groups (HTT Definition 6.5.1.1) along arbitrary morphisms `e : y ⟶ z` in an `∞`-topos:
   - `exists_sphereCotensorArrowCone` and `sphereCotensorOverEdge`: pointwise sphere cotensor along
     `e` as an edge of `ArrowsOver e`;
   - `existsUnique_sphereHomotopyGroupOverEdge`, `sphereHomotopyGroupMap`, and
     `sphereHomotopyGroupTotalMap`: unique induced morphism `π_n(y) ⟶ e^*(π_n(z))` in `h(X_{/y})`
     and its total map `π_n(y) ⟶ π_n(z)` in `hX`;
   - `sphereHomotopyGroupTotalMap_comp_discrete_eq_of_homMk_eq`: homotopy invariance of
     `sphereHomotopyGroupTotalMap` after postcomposition into any `0`-truncated object `A`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.PointedGroupEMDefinition
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge arrowVertexOfEdge_eq
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one boundaryLastVertex
    exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.BandedGerbeCompatibility

noncomputable section

/-! ## Section 1: Slice pullbacks, constant slice objects, and constant group objects -/

section ConstantSlicePullbacks

/-- Slice pullback preserves `k`-truncated objects in any quasicategory. -/
theorem isTruncatedObject_functor {C : SSet.{u}} [C.Quasicategory] {z y : C _⦋0⦌} {e : Edge z y}
    (P : SlicePullback (SSet.const z) (SSet.const y) (SSet.yonedaEquiv.symm e.edge))
    {k : ℤ} {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hv : IsTruncatedObject k v) : IsTruncatedObject k (P.functor.app (op ⦋0⦌) v) := by
  rw [← overcategoryVertex_overVertexEdgeStruct y v,
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory] at hv
  rw [← overcategoryVertex_overVertexEdgeStruct z (P.functor.app (op ⦋0⦌) v),
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
  exact isTruncatedMorphism_left_of_isPullbackSquare (P.isPullbackSquare_objectSquare v)
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor v, (P.objectSquare_zero v).symm,
      (P.objectSquare_one v).symm, P.yonedaEquiv_symm_overVertexEdgeStruct v⟩ hv

/-- The fibre functor `h(C_{/y}) ⥤ hC` of a slice pullback `P` along an edge `u : t ⟶ y`. -/
@[expose] def slicePullbackFibreFunctor {C : SSet.{u}} {t y : C _⦋0⦌} {u : Edge t y}
    (P : SlicePullback (SSet.const t) (SSet.const y) (SSet.yonedaEquiv.symm u.edge)) :
    (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ⥤
      C.HomotopyCategory :=
  SSet.mapHomotopyCategory (P.functor ≫ simplicialOvercategoryProjection (SSet.const t))

/-- When `t` is final in an `∞`-topos `X`, `slicePullbackFibreFunctor P : h(X_{/y}) ⥤ hX`
preserves all finite products. -/
theorem preservesFiniteProducts_slicePullbackFibreFunctor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {t y : X _⦋0⦌} (ht : IsFinal X t) {u : Edge t y}
    (P : SlicePullback (SSet.const t) (SSet.const y) (SSet.yonedaEquiv.symm u.edge)) :
    PreservesFiniteProducts (slicePullbackFibreFunctor P) := by
  let S := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : S.Quasicategory := quasicategory_simplicialOvercategory _
  let hS : IsInfinityTopos.{u, u + 1} S := isInfinityTopos_simplicialOvercategory hX y
  let F : S ⟶ X := P.functor ≫ simplicialOvercategoryProjection (SSet.const t)
  have hPres (n : ℕ) : PreservesLimitsOfShape (Discrete (Fin n)) (slicePullbackFibreFunctor P) := by
    let J := ULift.{u + 1} (Fin n)
    have : Finite J := Finite.of_equiv (Fin n) Equiv.ulift.symm
    let eJ : Discrete J ≌ Discrete (Fin n) := Discrete.equivalence Equiv.ulift
    have hPresJ : PreservesLimitsOfShape (Discrete J) (slicePullbackFibreFunctor P) := by
      refine ⟨fun {K} ↦ ?_⟩
      let z : J → S _⦋0⦌ := fun j ↦ HomotopyCategory.objEquiv (K.obj ⟨j⟩)
      obtain ⟨q, hq, hlim⟩ := hS.connectivityAmbient.exists_isProductDiagram z
      have hz (j : J) : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j) = z j := by
        rw [hq, discreteDiagram_app_zero]
      have hlimF : IsProductDiagram (q ≫ F) := P.isLimitDiagram_comp_functor_projection ht hlim
      obtain ⟨hFan⟩ := hlim.nonempty_isLimit_fan
      obtain ⟨hFanF⟩ := hlimF.nonempty_isLimit_fan
      let D : Discrete J ⥤ S.HomotopyCategory :=
        Discrete.functor fun j ↦ HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j))
      let isoD : D ≅ K := Discrete.natIso fun j ↦
        eqToIso (by
          dsimp only [D, Discrete.functor_obj, Discrete.functor_obj_eq_as]
          rw [hz j.as]
          exact HomotopyCategory.objEquiv.symm_apply_apply _)
      let c₀ : Cone D := Fan.mk (HomotopyCategory.mk (limitConeApex q)) fun j : J ↦
        homMk (limitConeLeg q (discreteVertex j))
      have hc₀ : IsLimit c₀ := hFan
      let DF : Discrete J ⥤ X.HomotopyCategory :=
        Discrete.functor fun j ↦ HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ (q ≫ F)).app (op ⦋0⦌) (discreteVertex j))
      let isoDF : D ⋙ slicePullbackFibreFunctor P ≅ DF :=
        Discrete.natIso fun j ↦ eqToIso (by
          dsimp only [D, DF, Functor.comp_obj, Discrete.functor_obj, Discrete.functor_obj_eq_as]
          change HomotopyCategory.mk (F.app (op ⦋0⦌)
            ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j.as))) = _
          rw [← Category.assoc]
          rfl)
      let cF : Cone DF := Fan.mk (HomotopyCategory.mk (limitConeApex (q ≫ F))) fun j : J ↦
        homMk (limitConeLeg (q ≫ F) (discreteVertex j))
      have hMapLim : IsLimit ((slicePullbackFibreFunctor P).mapCone c₀) := by
        refine (IsLimit.postcomposeHomEquiv isoDF ((slicePullbackFibreFunctor P).mapCone c₀)).1 ?_
        refine IsLimit.ofIsoLimit hFanF (Cone.ext (eqToIso (by
          change HomotopyCategory.mk (limitConeApex (q ≫ F)) =
            HomotopyCategory.mk (F.app (op ⦋0⦌) (limitConeApex q))
          congr 1)) fun j ↦ ?_)
        dsimp only [Cone.postcompose, Functor.mapCone_pt, Functor.mapCone_π_app, c₀, Fan.mk_pt,
          Fan.mk_π_app, isoDF, Discrete.natIso_hom_app]
        have hEdgeEq {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
            {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge) :
            homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          subst ha hb
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
        have hleg_edge : (limitConeLeg (q ≫ F) (discreteVertex j.as)).edge =
            ((limitConeLeg q (discreteVertex j.as)).map F).edge := by
          apply SSet.yonedaEquiv.symm.injective
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
          change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ F
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc, Category.assoc]
        have h1 := hEdgeEq
          (show limitConeApex (q ≫ F) = F.app (op ⦋0⦌) (limitConeApex q) by
            change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q ≫ F)) =
              F.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))
            rw [← Category.assoc, SSet.yonedaEquiv_comp])
          (show (simplicialJoinInr _ _ ≫ q ≫ F).app (op ⦋0⦌) (discreteVertex j.as) =
              F.app (op ⦋0⦌) ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j.as)) by
            rw [← Category.assoc]; rfl)
          hleg_edge
        exact h1.trans (by
          change eqToHom _ ≫ homotopyCategoryMap F (homMk (limitConeLeg q (discreteVertex j.as))) ≫ eqToHom _ = _
          simp only [homotopyCategoryMap, eqToIso]
          rfl)
      have hPresD : PreservesLimit D (slicePullbackFibreFunctor P) :=
        preservesLimit_of_preserves_limit_cone hc₀ hMapLim
      exact preservesLimit_of_iso_diagram (slicePullbackFibreFunctor P) isoD
    exact preservesLimitsOfShape_of_equiv eJ (slicePullbackFibreFunctor P)
  exact ⟨hPres⟩

/-- Canonical comparison map `P.functor (y × A) ⟶ z × A` in `h(X_{/z})` for a slice pullback `P`
along `e : z ⟶ y` and binary products `y × A` and `z × A`. -/
def pullbackConstantSliceMap {X : SSet.{u + 1}} [X.Quasicategory] {z y A : X _⦋0⦌}
    {e : Edge z y} (P : SlicePullback (SSet.const z) (SSet.const y) (SSet.yonedaEquiv.symm e.edge))
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y)
    (πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqz : simplicialJoinInr _ _ ≫ qz = coprod.desc (SSet.const z) (SSet.const A))
    (hlimz : IsLimitDiagram qz)
    {πz₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) z}
    {πz₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) A}
    (hz₁ : SSet.yonedaEquiv.symm πz₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qz)
    (hz₂ : SSet.yonedaEquiv.symm πz₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qz) :
    HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex πy₁)) ⟶
      HomotopyCategory.mk (overcategoryVertex πz₁) :=
  let v := P.functor.app (op ⦋0⦌) (overcategoryVertex πy₁)
  eqToHom (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct z v).symm) ≫
    (hlimz.exists_sliceSourceHom_comp_eq hqz hz₁ hz₂ (overVertexEdgeStruct z v)
      (homMk (P.edge (overcategoryVertex πy₁)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
        homMk πy₂)).choose

/-- Defining property of `pullbackConstantSliceMap`: on underlying morphisms in `hX`, postcomposing
with `πz₂ : z × A ⟶ A` recovers `P.edge (y × A) ≫ πy₂`. -/
theorem sliceSourceHom_pullbackConstantSliceMap_comp {X : SSet.{u + 1}} [X.Quasicategory]
    {z y A : X _⦋0⦌} {e : Edge z y}
    (P : SlicePullback (SSet.const z) (SSet.const y) (SSet.yonedaEquiv.symm e.edge))
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y)
    (πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqz : simplicialJoinInr _ _ ≫ qz = coprod.desc (SSet.const z) (SSet.const A))
    (hlimz : IsLimitDiagram qz)
    {πz₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) z}
    {πz₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) A}
    (hz₁ : SSet.yonedaEquiv.symm πz₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qz)
    (hz₂ : SSet.yonedaEquiv.symm πz₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qz) :
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map
        (pullbackConstantSliceMap P πy₁ πy₂ hqz hlimz hz₁ hz₂) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πz₁)) ≫
      homMk πz₂ =
      homMk (P.edge (overcategoryVertex πy₁)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
        homMk πy₂ := by
  let v := P.functor.app (op ⦋0⦌) (overcategoryVertex πy₁)
  let g := (hlimz.exists_sliceSourceHom_comp_eq hqz hz₁ hz₂ (overVertexEdgeStruct z v)
    (homMk (P.edge (overcategoryVertex πy₁)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
      homMk πy₂)).choose
  have hg : sliceSourceHom g ≫ homMk πz₂ =
      homMk (P.edge (overcategoryVertex πy₁)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
        homMk πy₂ :=
    (hlimz.exists_sliceSourceHom_comp_eq hqz hz₁ hz₂ (overVertexEdgeStruct z v) _).choose_spec
  change (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map
      (eqToHom (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct z v).symm) ≫ g) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πz₁)) ≫
      homMk πz₂ = _
  rw [Functor.map_comp, eqToHom_map, Category.assoc]
  have hsrc : sliceSourceHom g =
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex (overVertexEdgeStruct z v)).symm) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map g ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πz₁)) := rfl
  have hcancel : eqToHom (congrArg (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const z))).obj
        (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct z v).symm)) =
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex (overVertexEdgeStruct z v)).symm) := by
    rfl
  rw [hcancel]
  rw [hsrc] at hg
  calc
    eqToHom _ ≫ (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map g ≫
        eqToHom _ ≫ homMk πz₂
      = (eqToHom _ ≫ (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map g ≫
          eqToHom _) ≫ homMk πz₂ := by simp only [Category.assoc]
    _ = _ := hg

/-- Helper: extract an edge leg from a cone `q : Δ[0] ⋆ S ⟶ C`. -/
private theorem exists_cone_edge_leg {C S : SSet.{u}} {p : S ⟶ C}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = p)
    (i : (Δ[0] : SSet.{u}) ⟶ S) {z : C _⦋0⦌} (hi : i ≫ p = SSet.const z) :
    ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q)) z,
      SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q := by
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
    rw [← sourcePoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
    rw [← targetPoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
  refine ⟨Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ q)) ?_ ?_,
      Equiv.symm_apply_apply _ _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₁, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₀, ← Category.assoc,
      simplicialJoinInr_naturality, Category.assoc, hq, hi, SSet.yonedaEquiv_const]

/-- The canonical morphism `u^*(y × A) ⟶ A` in `hX` induced by pulling back `y × A ⟶ y` along
`u : t ⟶ y`. -/
@[expose] def pullbackConstantSliceAtFinalHom {X : SSet.{u}} {t y A : X _⦋0⦌} {u : Edge t y}
    (P : SlicePullback (SSet.const t) (SSet.const y) (SSet.yonedaEquiv.symm u.edge))
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y)
    (πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A) :
    (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk (overcategoryVertex πy₁)) ⟶
      HomotopyCategory.mk A :=
  homMk (P.edge (overcategoryVertex πy₁)) ≫
    eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
    homMk πy₂

/-- **Pullback of `y × A` along any point `u : 1_X ⟶ y` is canonically isomorphic to `A`.**
In any quasicategory `X` with final object `t` and binary product `y × A`, pulling back `y × A`
along `u : t ⟶ y` via any `SlicePullback` `P` gives an isomorphism
`P.edge (y × A) ≫ πy₂ : u^*(y × A) ≅ A` in `hX`. -/
theorem isIso_pullbackConstantSliceAtFinal {X : SSet.{u}} [X.Quasicategory] {t y A : X _⦋0⦌}
    (ht : IsFinal X t) {u : Edge t y}
    (P : SlicePullback (SSet.const t) (SSet.const y) (SSet.yonedaEquiv.symm u.edge))
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qy) :
    IsIso (pullbackConstantSliceAtFinalHom P πy₁ πy₂) := by
  let S := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ X)
  let : S.Quasicategory := quasicategory_simplicialOvercategory _
  let πt : S ⟶ X := simplicialOvercategoryProjection (SSet.const t)
  have htriv : (monomorphisms SSet.{u}).rlp πt := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  -- Lift `qy` along the trivial Kan fibration `πt : X_{/t} ⟶ X` from the empty subcomplex `⊥`.
  let botSub : (simplicialJoin (Δ[0] : SSet.{u}) twoPoints).Subcomplex := ⊥
  have hbot : monomorphisms SSet.{u} botSub.ι := by
    rw [monomorphisms.iff]
    infer_instance
  have sq : CommSq ((SSet.Subcomplex.isInitialBot (X := simplicialJoin (Δ[0] : SSet.{u}) twoPoints)).to S)
      botSub.ι πt qy :=
    ⟨(SSet.Subcomplex.isInitialBot (X := simplicialJoin (Δ[0] : SSet.{u}) twoPoints)).hom_ext _ _⟩
  obtain ⟨l⟩ := (htriv _ hbot).sq_hasLift sq |>.exists_lift
  let qtilde : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ S := l.l
  have hqtilde : qtilde ≫ πt = qy := l.fac_right
  have hlimtilde : IsLimitDiagram qtilde :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms htriv) qtilde).1 (hqtilde.symm ▸ hlimy)
  let vy : S _⦋0⦌ := SSet.yonedaEquiv ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫
    simplicialJoinInr _ _ ≫ qtilde)
  let vA : S _⦋0⦌ := SSet.yonedaEquiv ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫
    simplicialJoinInr _ _ ≫ qtilde)
  have hqtilde_base : simplicialJoinInr _ _ ≫ qtilde = coprod.desc (SSet.const vy) (SSet.const vA) := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [coprod.inr_desc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨ev₁, hev₁⟩ := exists_cone_edge_leg qtilde hqtilde_base coprod.inl (coprod.inl_desc _ _)
  obtain ⟨ev₂, hev₂⟩ := exists_cone_edge_leg qtilde hqtilde_base coprod.inr (coprod.inr_desc _ _)
  obtain ⟨σ, hσ, hσSides⟩ := hlimtilde.exists_isPullbackSquare_pair hqtilde_base hev₁ hev₂
  have hvy_proj : πt.app (op ⦋0⦌) vy = y := by
    have h1 : (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫ simplicialJoinInr _ _ ≫ qy =
        SSet.const y := by rw [hqy, coprod.inl_desc]
    rw [← hqtilde, ← Category.assoc, ← Category.assoc] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  have hvA_proj : πt.app (op ⦋0⦌) vA = A := by
    have h1 : (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫ simplicialJoinInr _ _ ≫ qy =
        SSet.const A := by rw [hqy, coprod.inr_desc]
    rw [← hqtilde, ← Category.assoc, ← Category.assoc] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  have hev₁_edge : (ev₁.map πt).edge = πy₁.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hev₁, hy₁, Category.assoc, Category.assoc,
      hqtilde]
  have hev₂_edge : (ev₂.map πt).edge = πy₂.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hev₂, hy₂, Category.assoc, Category.assoc,
      hqtilde]
  have hApexEq : πt.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qtilde)) =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hqtilde]
  let v := overcategoryVertex πy₁
  have hTargetEq : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy) :=
    simplicialOvercategoryProjection_overcategoryVertex πy₁
  have hPaste := (P.isPullbackSquare_objectSquare v).isIso_homMk_comp hσ
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor v, (P.objectSquare_zero v).symm,
      (P.objectSquare_one v).symm, P.yonedaEquiv_symm_overVertexEdgeStruct v⟩
    ⟨by rw [overVertexEdgeStruct_overcategoryVertex, ← hev₁_edge, hσSides.left],
      by
        change SSet.yonedaEquiv.symm ((ev₂.map πt).ofEq (hApexEq.trans hTargetEq.symm) rfl).edge = _
        exact hσSides.top,
      by
        have h' : ((overVertexEdgeStruct t vy).ofEq hvy_proj rfl).edge = (overVertexEdgeStruct t vy).edge := rfl
        rw [h']
        exact hσSides.bottom,
      hσSides.right⟩ (by
        obtain ⟨htTerm⟩ :=
          ((isTruncatedObject_neg_two_iff_isHFinal _).1
            ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
        rw [htTerm.hom_ext (homMk u ≫ homMk ((overVertexEdgeStruct t vy).ofEq hvy_proj rfl)) (𝟙 _)]
        infer_instance)
  have hIso'' : IsIso ((homMk (P.edge v) ≫
      homMk ((ev₂.map πt).ofEq (hApexEq.trans hTargetEq.symm) rfl)) ≫
      eqToHom (congrArg HomotopyCategory.mk hvA_proj)) := by
    have := hPaste
    infer_instance
  have hSimpl : (homMk (P.edge v) ≫
      homMk ((ev₂.map πt).ofEq (hApexEq.trans hTargetEq.symm) rfl)) ≫
      eqToHom (congrArg HomotopyCategory.mk hvA_proj) =
      pullbackConstantSliceAtFinalHom P πy₁ πy₂ := by
    unfold pullbackConstantSliceAtFinalHom
    rw [Category.assoc]
    congr 1
    have hEdgeEq {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
        {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge) :
        homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) =
          eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ := by
      subst ha hb
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    exact hEdgeEq hTargetEq hvA_proj hev₂_edge
  rwa [← hSimpl]

/-- The canonical isomorphism `u^*(y × A) ≅ A` in `hX` induced by pulling back `y × A ⟶ y` along
a point `u : 1_X ⟶ y`. -/
def pullbackConstantSliceAtFinalIso {X : SSet.{u}} [X.Quasicategory] {t y A : X _⦋0⦌}
    (ht : IsFinal X t) {u : Edge t y}
    (P : SlicePullback (SSet.const t) (SSet.const y) (SSet.yonedaEquiv.symm u.edge))
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qy) :
    (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk (overcategoryVertex πy₁)) ≅
      HomotopyCategory.mk A :=
  haveI := isIso_pullbackConstantSliceAtFinal ht P hqy hlimy hy₁ hy₂
  asIso (pullbackConstantSliceAtFinalHom P πy₁ πy₂)

/-- The canonical bijection `Hom_{h(X_{/y})}(W, y × A) ≃ Hom_{hX}(src(W), A)` for a binary product
cone `qy` for `(y, A)`. -/
def constantSliceRepresentableEquiv {X : SSet.{u}} [X.Quasicategory] {y A : X _⦋0⦌}
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qy)
    (W : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory) :
    (W ⟶ HomotopyCategory.mk (overcategoryVertex πy₁)) ≃
      ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).obj W ⟶
        HomotopyCategory.mk A) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine Equiv.ofBijective
    (fun α ↦ (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map α ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
      homMk πy₂)
    ⟨fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
  · induction W using HomotopyCategory.rec with
    | mk d =>
      let e := overVertexEdgeStruct y d
      have hd : overcategoryVertex e = d := overcategoryVertex_overVertexEdgeStruct y d
      let α' : HomotopyCategory.mk (overcategoryVertex e) ⟶ HomotopyCategory.mk (overcategoryVertex πy₁) :=
        eqToHom (congrArg HomotopyCategory.mk hd) ≫ α
      let β' : HomotopyCategory.mk (overcategoryVertex e) ⟶ HomotopyCategory.mk (overcategoryVertex πy₁) :=
        eqToHom (congrArg HomotopyCategory.mk hd) ≫ β
      have hαβ' : sliceSourceHom α' ≫ homMk πy₂ = sliceSourceHom β' ≫ homMk πy₂ := by
        have hEqComp (γ : HomotopyCategory.mk d ⟶ HomotopyCategory.mk (overcategoryVertex πy₁)) :
            sliceSourceHom (eqToHom (congrArg HomotopyCategory.mk hd) ≫ γ) ≫ homMk πy₂ =
              (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map γ ≫
                eqToHom (congrArg HomotopyCategory.mk
                  (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
                homMk πy₂ := by
          unfold sliceSourceHom
          rw [Functor.map_comp, eqToHom_map]
          have hEqId {a b : X.HomotopyCategory} (h₁ : a = b) (h₂ : b = a) :
              eqToHom h₁ ≫ eqToHom h₂ = 𝟙 a := by subst h₁; simp
          have h1 : eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex e).symm) ≫
              eqToHom (congrArg (SSet.mapHomotopyCategory
                (simplicialOvercategoryProjection (SSet.const y))).obj
                (congrArg HomotopyCategory.mk hd)) = 𝟙 _ := hEqId _ _
          have hAssoc {a₁ a₂ a₄ a₅ a₆ : X.HomotopyCategory}
              (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₁) (f₃ : a₁ ⟶ a₄) (f₄ : a₄ ⟶ a₅) (f₅ : a₅ ⟶ a₆)
              (h₁₂ : f₁ ≫ f₂ = 𝟙 a₁) :
              (f₁ ≫ (f₂ ≫ f₃) ≫ f₄) ≫ f₅ = f₃ ≫ f₄ ≫ f₅ := by
            rw [← Category.assoc, ← Category.assoc, h₁₂, Category.id_comp, Category.assoc]
          exact hAssoc _ _ _ _ _ h1
        exact (hEqComp α).trans (hαβ.trans (hEqComp β).symm)
      have heq := hlimy.eq_of_sliceSourceHom_comp_eq hqy hy₁ hy₂ hαβ'
      have := congrArg (eqToHom (congrArg HomotopyCategory.mk hd.symm) ≫ ·) heq
      simpa only [α', β', ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] using this
  · induction W using HomotopyCategory.rec with
    | mk d =>
      let e := overVertexEdgeStruct y d
      have hd : overcategoryVertex e = d := overcategoryVertex_overVertexEdgeStruct y d
      obtain ⟨α', hα'⟩ := hlimy.exists_sliceSourceHom_comp_eq hqy hy₁ hy₂ e g
      refine ⟨eqToHom (congrArg HomotopyCategory.mk hd.symm) ≫ α', ?_⟩
      dsimp only
      rw [Functor.map_comp, eqToHom_map]
      have h1 : eqToHom (congrArg (SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const y))).obj
          (congrArg HomotopyCategory.mk hd.symm)) =
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex e).symm) := rfl
      rw [h1]
      unfold sliceSourceHom at hα'
      calc
        (eqToHom _ ≫ (SSet.mapHomotopyCategory _).map α') ≫ eqToHom _ ≫ homMk πy₂
          = (eqToHom _ ≫ (SSet.mapHomotopyCategory _).map α' ≫ eqToHom _) ≫ homMk πy₂ := by
              simp only [Category.assoc]
        _ = g := hα'

@[simp]
theorem constantSliceRepresentableEquiv_apply {X : SSet.{u}} [X.Quasicategory] {y A : X _⦋0⦌}
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qy)
    (W : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory)
    (α : W ⟶ HomotopyCategory.mk (overcategoryVertex πy₁)) :
    constantSliceRepresentableEquiv hqy hlimy hy₁ hy₂ W α =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map α ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
        homMk πy₂ := by
  unfold constantSliceRepresentableEquiv
  rfl

/-- **The constant group object `y × A` in `h(X_{/y})`.**
Given a group object `A` in `hX` and a binary product `y × A`, endows `y × A ⟶ y` with the
canonical group object structure in `h(X_{/y})` whose represented group presheaf is
`W ↦ Hom_{hX}(src(W), A)`. -/
@[instance_reducible]
def constantSliceGrpObj {X : SSet.{u}} [X.Quasicategory]
    [CartesianMonoidalCategory X.HomotopyCategory] {y A : X _⦋0⦌}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory]
    [GrpObj (HomotopyCategory.mk A)]
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qy) :
    GrpObj (HomotopyCategory.mk (overcategoryVertex πy₁)) := by
  let S := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  let π := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
  let F : S.HomotopyCategoryᵒᵖ ⥤ GrpCat.{u} :=
    { obj := fun W ↦ GrpCat.of (π.obj W.unop ⟶ HomotopyCategory.mk A)
      map := fun {W₁ W₂} f ↦ GrpCat.ofHom (MonoidHom.mk' (fun g ↦ π.map f.unop ≫ g)
        (fun a b ↦ by
          rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]))
      map_id := fun W ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u}) _ _ fun g ↦ ?_
        change π.map (𝟙 W.unop) ≫ g = g
        rw [π.map_id, Category.id_comp]
      map_comp := fun f g ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u}) _ _ fun h ↦ ?_
        change π.map (g.unop ≫ f.unop) ≫ h = π.map g.unop ≫ π.map f.unop ≫ h
        rw [π.map_comp, Category.assoc] }
  let rep : (F ⋙ forget _).RepresentableBy (HomotopyCategory.mk (overcategoryVertex πy₁)) :=
    { homEquiv := fun {W} ↦ constantSliceRepresentableEquiv hqy hlimy hy₁ hy₂ W
      homEquiv_comp := fun {W₁ W₂} f α ↦ by
        rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply]
        change π.map (f ≫ α) ≫ _ = π.map f ≫ π.map α ≫ _
        rw [π.map_comp, Category.assoc] }
  exact GrpObj.ofRepresentableBy (HomotopyCategory.mk (overcategoryVertex πy₁)) F rep

/-- Evaluating multiplication in `constantSliceGrpObj` on `πy₂ : y × A ⟶ A`. -/
theorem constantSliceGrpObj_mul_comp {X : SSet.{u}} [X.Quasicategory]
    [CartesianMonoidalCategory X.HomotopyCategory] {y A : X _⦋0⦌}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory]
    [GrpObj (HomotopyCategory.mk A)]
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qy)
    {W : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory}
    (α β : W ⟶ HomotopyCategory.mk (overcategoryVertex πy₁)) :
    letI := constantSliceGrpObj hqy hlimy hy₁ hy₂
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map (α * β) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
      homMk πy₂ =
      ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map α ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
        homMk πy₂) *
      ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map β ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
        homMk πy₂) := by
  let := constantSliceGrpObj hqy hlimy hy₁ hy₂
  let S := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  let π := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
  let F : S.HomotopyCategoryᵒᵖ ⥤ GrpCat.{u} :=
    { obj := fun W ↦ GrpCat.of (π.obj W.unop ⟶ HomotopyCategory.mk A)
      map := fun {W₁ W₂} f ↦ GrpCat.ofHom (MonoidHom.mk' (fun g ↦ π.map f.unop ≫ g)
        (fun a b ↦ by rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]))
      map_id := fun W ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u}) _ _ fun g ↦ ?_
        change π.map (𝟙 W.unop) ≫ g = g
        rw [π.map_id, Category.id_comp]
      map_comp := fun f g ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u}) _ _ fun h ↦ ?_
        change π.map (g.unop ≫ f.unop) ≫ h = π.map g.unop ≫ π.map f.unop ≫ h
        rw [π.map_comp, Category.assoc] }
  let rep : (F ⋙ forget _).RepresentableBy (HomotopyCategory.mk (overcategoryVertex πy₁)) :=
    { homEquiv := fun {W} ↦ constantSliceRepresentableEquiv hqy hlimy hy₁ hy₂ W
      homEquiv_comp := fun {W₁ W₂} f α ↦ by
        rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply]
        change π.map (f ≫ α) ≫ _ = π.map f ≫ π.map α ≫ _
        rw [π.map_comp, Category.assoc] }
  have hmul := map_mul ((yonedaGrpObjIsoOfRepresentableBy _ F rep).hom.app (op W)).hom α β
  change constantSliceRepresentableEquiv hqy hlimy hy₁ hy₂ W (α * β) =
    constantSliceRepresentableEquiv hqy hlimy hy₁ hy₂ W α *
      constantSliceRepresentableEquiv hqy hlimy hy₁ hy₂ W β at hmul
  rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply,
    constantSliceRepresentableEquiv_apply] at hmul
  exact hmul

/-- **Pullback of `y × A` along `u : 1_X ⟶ y` is a group isomorphism `u^*(y × A) ≅ A`.** -/
theorem isMonHom_pullbackConstantSliceAtFinalIso {X : SSet.{u + 1}} [X.Quasicategory]
    [CartesianMonoidalCategory X.HomotopyCategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {t y A : X _⦋0⦌} (ht : IsFinal X t) {u : Edge t y}
    (P : SlicePullback (SSet.const t) (SSet.const y) (SSet.yonedaEquiv.symm u.edge))
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [GrpObj (HomotopyCategory.mk A)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy) :
    letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
      preservesFiniteProducts_slicePullbackFibreFunctor hX ht P
    letI : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI := constantSliceGrpObj hqy hlimy hy₁ hy₂
    letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk (overcategoryVertex πy₁))
    IsMonHom (pullbackConstantSliceAtFinalIso ht P hqy hlimy hy₁ hy₂).hom := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX ht P
  let : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := constantSliceGrpObj hqy hlimy hy₁ hy₂
  let := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk (overcategoryVertex πy₁))
  let F := slicePullbackFibreFunctor P
  let Z := HomotopyCategory.mk (overcategoryVertex πy₁)
  let θ : F.obj Z ⟶ HomotopyCategory.mk A :=
    (pullbackConstantSliceAtFinalIso ht P hqy hlimy hy₁ hy₂).hom
  have hθ_def : θ = homMk (P.edge (overcategoryVertex πy₁)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
      homMk πy₂ := rfl
  have hnat {a b : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (σ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
      F.map σ ≫ homMk (P.edge b) =
        homMk (P.edge a) ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map σ := by
    obtain ⟨eσ, rfl⟩ := exists_edge_of_homotopyCategory_hom σ
    exact (P.homMk_edge_naturality eσ).symm
  have hmul : μ[F.obj Z] ≫ θ = (θ ⊗ₘ θ) ≫ μ[HomotopyCategory.mk A] := by
    change (Functor.LaxMonoidal.μ F Z Z ≫ F.map μ[Z]) ≫ θ = (θ ⊗ₘ θ) ≫ μ[HomotopyCategory.mk A]
    rw [Category.assoc]
    obtain ⟨w, hw⟩ : ∃ w, HomotopyCategory.mk w = Z ⊗ Z :=
      ⟨HomotopyCategory.objEquiv (Z ⊗ Z), HomotopyCategory.objEquiv.symm_apply_apply _⟩
    have hmul_eq : F.map μ[Z] ≫ θ =
        lift (F.map (fst Z Z) ≫ θ) (F.map (snd Z Z) ≫ θ) ≫ μ[HomotopyCategory.mk A] := by
      have hKey {W : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory}
          (w₀ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
          (hW : HomotopyCategory.mk w₀ = W) (α β : W ⟶ Z) :
          F.map (α * β) ≫ θ = lift (F.map α ≫ θ) (F.map β ≫ θ) ≫ μ[HomotopyCategory.mk A] := by
        subst hW
        have hPush (γ : HomotopyCategory.mk w₀ ⟶ Z) :
            F.map γ ≫ θ = homMk (P.edge w₀) ≫
              (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map γ ≫
              eqToHom (congrArg HomotopyCategory.mk
                (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫
              homMk πy₂ := by
          have hStep {a₁ a₂ a₃ a₄ : X.HomotopyCategory}
              (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄)
              {b₂ : X.HomotopyCategory} (g₁ : a₁ ⟶ b₂) (g₂ : b₂ ⟶ a₃)
              (h : f₁ ≫ f₂ = g₁ ≫ g₂) :
              f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ ≫ f₃ := by
            rw [← Category.assoc, h, Category.assoc]
          exact hStep (F.map γ) (homMk (P.edge (overcategoryVertex πy₁)))
            (eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫ homMk πy₂)
            (homMk (P.edge w₀))
            ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map γ)
            (hnat γ)
        rw [hPush (α * β), hPush α, hPush β]
        have hcomp := constantSliceGrpObj_mul_comp hqy hlimy hy₁ hy₂ α β
        have hMulPush {a b : X.HomotopyCategory} (h : a ⟶ b) (x₁ x₂ : b ⟶ HomotopyCategory.mk A) :
            h ≫ (x₁ * x₂) = lift (h ≫ x₁) (h ≫ x₂) ≫ μ[HomotopyCategory.mk A] := by
          rw [Hom.mul_def, ← Category.assoc, comp_lift]
        exact (congrArg (homMk (P.edge w₀) ≫ ·) hcomp).trans (hMulPush _ _ _)
      have h1 := hKey w hw (fst Z Z) (snd Z Z)
      have h2 : fst Z Z * snd Z Z = μ[Z] := by
        rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
      rwa [h2] at h1
    rw [hmul_eq, ← Category.assoc, comp_lift, tensorHom_def]
    have hμ_fst : Functor.LaxMonoidal.μ F Z Z ≫ F.map (fst Z Z) = fst (F.obj Z) (F.obj Z) :=
      Functor.Monoidal.μ_fst F Z Z
    have hμ_snd : Functor.LaxMonoidal.μ F Z Z ≫ F.map (snd Z Z) = snd (F.obj Z) (F.obj Z) :=
      Functor.Monoidal.μ_snd F Z Z
    rw [← Category.assoc, hμ_fst, ← Category.assoc, hμ_snd]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [whiskerRight_fst, whiskerLeft_fst]
    · simp [whiskerLeft_snd]
  have hone : η[F.obj Z] ≫ θ = η[HomotopyCategory.mk A] := by
    have h1 : (η[F.obj Z] ≫ θ) * (η[F.obj Z] ≫ θ) = η[F.obj Z] ≫ θ := by
      rw [Hom.mul_def, ← lift_map, Category.assoc, ← hmul, ← Category.assoc]
      have hη : lift (η[F.obj Z]) (η[F.obj Z]) ≫ μ[F.obj Z] = η[F.obj Z] := by
        have h2 : (1 : 𝟙_ X.HomotopyCategory ⟶ F.obj Z) = η[F.obj Z] := by
          rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
        simpa only [Hom.mul_def, h2] using one_mul (1 : 𝟙_ X.HomotopyCategory ⟶ F.obj Z)
      rw [hη]
    have h2 : η[F.obj Z] ≫ θ = (1 : 𝟙_ X.HomotopyCategory ⟶ HomotopyCategory.mk A) :=
      mul_eq_left.1 h1
    exact h2.trans (by rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp])
  exact ⟨hone, hmul⟩

end ConstantSlicePullbacks

/-! ## Section 2: Unconditional functoriality of sphere homotopy groups -/

section SphereHomotopyGroupFunctoriality

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- Given an edge `e : y ⟶ z` in an `∞`-topos `X` and `n : ℕ`, there exists a pointwise limit cone
`Q : Δ[0] ⋆ ∂Δ[n + 1] ⟶ Fun(Δ¹, X)` on the constant diagram at `arrowVertexOfEdge e`, whose
endpoints `Q ≫ arrowEndpoint X 0` and `Q ≫ arrowEndpoint X 1` are sphere cotensor limit cones for
`y` and `z`. -/
theorem exists_sphereCotensorArrowCone (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {y z : X _⦋0⦌} (e : Edge y z) :
    ∃ Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj X,
      simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e) ∧
      IsLimitDiagram Q ∧
      IsLimitDiagram (Q ≫ arrowEndpoint X 0) ∧
      IsLimitDiagram (Q ≫ arrowEndpoint X 1) := by
  have : (∂Δ[n + 1] : SSet.{u + 1}).Finite := inferInstance
  obtain ⟨Q, hQbase, hQlim, hQpt⟩ :=
    exists_pointwiseLimitDiagram (K := (∂Δ[n + 1] : SSet.{u + 1})) (A := (Δ[1] : SSet.{u + 1}))
      (C := X) (SSet.const (arrowVertexOfEdge e)) (fun a ↦ by
        obtain ⟨c, hc, hclim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[n + 1] : SSet.{u + 1})
          (SSet.const (arrowVertexOfEdge e) ≫ evalAtVertex a X)
        exact ⟨c, hc, hclim⟩)
  refine ⟨Q, hQbase, hQlim, hQpt (stdSimplex.obj₀Equiv.symm 0), hQpt (stdSimplex.obj₀Equiv.symm 1)⟩

omit [X.Quasicategory] in
/-- Endpoint `0` base equation for `Q ≫ arrowEndpoint X 0`. -/
theorem sphereCotensorArrowCone_base_zero {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e)) :
    simplicialJoinInr _ _ ≫ (Q ≫ arrowEndpoint X 0) = SSet.const y := by
  rw [← Category.assoc, hQ, SSet.const_comp, arrowVertexOfEdge_endpoint_zero]

omit [X.Quasicategory] in
/-- Endpoint `1` base equation for `Q ≫ arrowEndpoint X 1`. -/
theorem sphereCotensorArrowCone_base_one {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e)) :
    simplicialJoinInr _ _ ≫ (Q ≫ arrowEndpoint X 1) = SSet.const z := by
  rw [← Category.assoc, hQ, SSet.const_comp, arrowVertexOfEdge_endpoint_one]

omit [X.Quasicategory] in
/-- Evaluating a sphere-cotensor arrow cone `Q : Δ[0] ⋆ ∂Δ[n + 1] ⟶ Fun(Δ¹, X)` at a vertex
`k ∈ ∂Δ[n + 1]` gives a square `Δ[1] ⊗ Δ[1] ⟶ X` from `y^{Sⁿ} ⟶ y` to `z^{Sⁿ} ⟶ z`. -/
def sphereCotensorSquare {n : ℕ}
    (Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ X :=
  (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
    uncurry ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const k) ≫ Q)

omit [X.Quasicategory] in
/-- The apex edge `y^{Sⁿ} ⟶ z^{Sⁿ}` of a sphere-cotensor arrow cone `Q`. -/
def sphereCotensorApexEdge {n : ℕ}
    (Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫
        Q ≫ arrowEndpoint X 0))
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫
        Q ≫ arrowEndpoint X 1)) :=
  (arrowVertexEdge (SSet.yonedaEquiv
    (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫ Q))).ofEq
    (by rw [← SSet.yonedaEquiv_comp, Category.assoc])
    (by rw [← SSet.yonedaEquiv_comp, Category.assoc])

/-- The evaluation edge `apex(q) ⟶ x` of a constant-base cone `q : Δ[0] ⋆ S ⟶ C` at `k`. -/
def coneEvalEdge {C S : SSet.{u}} {x : C _⦋0⦌}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (k : S _⦋0⦌) :
    Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q)) x :=
  (exists_cone_edge_leg q hq (SSet.const k) (SSet.comp_const _ _)).choose

theorem coneEvalEdge_spec {C S : SSet.{u}} {x : C _⦋0⦌}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (k : S _⦋0⦌) :
    SSet.yonedaEquiv.symm (coneEvalEdge q hq k).edge =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q :=
  (exists_cone_edge_leg q hq (SSet.const k) (SSet.comp_const _ _)).choose_spec

theorem cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge {C S : SSet.{u}} {x : C _⦋0⦌}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (k : S _⦋0⦌) :
    cotensorEvaluation q hq k = overcategoryVertex (coneEvalEdge q hq k) :=
  cotensorEvaluation_eq_overcategoryVertex hq (coneEvalEdge_spec q hq k)

omit [X.Quasicategory] in
/-- The four sides of `sphereCotensorSquare Q k` are `coneEvalEdge Q₀ k`, `sphereCotensorApexEdge Q`,
`e`, and `coneEvalEdge Q₁ k`. -/
theorem isSquareWithSides_sphereCotensorSquare {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    IsSquareWithSides (sphereCotensorSquare Q k)
      (coneEvalEdge (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k)
      (sphereCotensorApexEdge Q) e
      (coneEvalEdge (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) := by
  let g : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const k) ≫ Q
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
    rw [← sourcePoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
    rw [← targetPoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
  have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫ Q := by
    dsimp only [g]
    rw [← Category.assoc, hδ₁, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const (arrowVertexOfEdge e) := by
    dsimp only [g]
    rw [← Category.assoc, hδ₀, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hQ,
      SSet.comp_const]
  have hbraid_left (i : Fin 2) :
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hbraid_right (i : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hUn (i : Fin 2) (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌)
      (hv : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ g =
        SSet.const v) :
      SSet.yonedaEquiv.symm (arrowVertexEdge v).edge =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry g := by
    have hpt : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry g =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
          uncurry ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ g) := by
      have hfac : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
            ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm i) :
              (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.comp_const]
      rw [hfac, Category.assoc, ← uncurry_natural_left]
    rw [hpt, hv]
    have hconst : (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) =
        SSet.yonedaEquiv.symm v :=
      (SSet.yonedaEquiv_symm_zero v).symm
    rw [hconst]
    exact Equiv.symm_apply_apply _ _
  constructor
  · -- left: `coneEvalEdge (Q ≫ arrowEndpoint X 0) k`
    dsimp only [sphereCotensorSquare]
    rw [← Category.assoc (lift _ _), hbraid_left 0, coneEvalEdge_spec]
    change g ≫ arrowEndpoint X 0 = _
    rw [← curry_uncurry g, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    rfl
  · -- top: `sphereCotensorApexEdge Q`
    dsimp only [sphereCotensorSquare]
    rw [← Category.assoc (lift _ _), hbraid_right 0]
    exact hUn 0 _ (by rw [← stdSimplex.δ_one_eq_const, hg₀, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply])
  · -- bottom: `e`
    dsimp only [sphereCotensorSquare]
    rw [← Category.assoc (lift _ _), hbraid_right 1]
    have hev : (arrowVertexEdge (arrowVertexOfEdge e)).edge = e.edge := by
      rw [arrowVertexEdge_edge_eq]
      have h1 : arrowVertexOfEdge e = SSet.functionSpaceVertexEquiv Δ[1] X (SSet.yonedaEquiv.symm e.edge) :=
        arrowVertexOfEdge_eq e
      rw [h1]
      change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv Δ[1] X (SSet.yonedaEquiv.symm e.edge)))) = _
      have hun : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv Δ[1] X
          (SSet.yonedaEquiv.symm e.edge))) = fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.yonedaEquiv.symm e.edge := by
        have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        simpa only [h0, Category.id_comp] using
          LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
            (SSet.yonedaEquiv.symm e.edge) (Δ[0] : SSet.{u + 1})
      rw [hun, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
    rw [← hev]
    exact hUn 1 (arrowVertexOfEdge e) (by rw [← stdSimplex.δ_zero_eq_const, hg₁])
  · -- right: `coneEvalEdge (Q ≫ arrowEndpoint X 1) k`
    dsimp only [sphereCotensorSquare]
    rw [← Category.assoc (lift _ _), hbraid_left 1, coneEvalEdge_spec]
    change g ≫ arrowEndpoint X 1 = _
    rw [← curry_uncurry g, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    rfl

omit [X.Quasicategory] in
/-- The morphism `y^{Sⁿ} ⟶ z^{Sⁿ}` over `e : y ⟶ z` as an edge of `ArrowsOver e`, with endpoints
`cotensorEvaluation (Q ≫ arrowEndpoint X 0) _ k` and `cotensorEvaluation (Q ≫ arrowEndpoint X 1) _ k`. -/
def sphereCotensorOverEdge {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k))
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k)) :=
  (isSquareWithSides_sphereCotensorSquare hQ k).overEdge.ofEq
    (congrArg ((ArrowsOver.ofSource e).app (op ⦋0⦌))
      (cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge _ _ k).symm)
    (congrArg ((ArrowsOver.ofTarget e).app (op ⦋0⦌))
      (cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge _ _ k).symm)

/-- **Unconditional functoriality of `π_n` in an `∞`-topos.**
Given any edge `e : y ⟶ z` in `X`, a pointwise sphere-cotensor arrow cone `Q` over `e`, a
`0`-truncation `τ_y : y^{Sⁿ} ⟶ t_y` in `X_{/y}`, and any morphism `τ_z : z^{Sⁿ} ⟶ t_z` in `X_{/z}`
with `0`-truncated target `t_z`, there is a unique morphism `ψ : t_y ⟶ t_z` in `h(ArrowsOver e)`
intertwining `τ_y` and `τ_z` with `sphereCotensorOverEdge hQ k`. -/
theorem existsUnique_sphereHomotopyGroupOverEdge (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {ty : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {tz : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τy : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k) ty)
    (τz : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) tz)
    (hτy : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τy.edge))
    (htz : IsTruncatedObject 0 tz) :
    ∃! ψ : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) ty) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌) tz),
      homotopyCategoryMap (ArrowsOver.ofSource e) (homMk τy) ≫ ψ =
        homMk (sphereCotensorOverEdge hQ k) ≫
          homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk τz) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e
  have hB (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk v ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) tz) ↦
          homotopyCategoryMap (ArrowsOver.ofSource e) χ ≫ homMk (P.overEdge tz) :=
    (ArrowsOver.bijective_comp (P.overEdge tz) (P.isCartesianEdge_overEdge tz)
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource v _)
  obtain ⟨χ, hχ⟩ := (hB _).2
    (homMk (sphereCotensorOverEdge hQ k) ≫ homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk τz))
  have hbij := ((isLocalizationMorphism_zero_iff_bijective _).1 hτy).2 _
    (isTruncatedObject_functor P htz)
  obtain ⟨χ', rfl⟩ := hbij.2 χ
  refine ⟨homotopyCategoryMap (ArrowsOver.ofSource e) χ' ≫ homMk (P.overEdge tz),
    ?_, fun ψ hψ ↦ ?_⟩
  · refine Eq.trans ?_ hχ
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc]
  · obtain ⟨χ'', rfl⟩ := (hB _).2 ψ
    refine congrArg (fun χ ↦ homotopyCategoryMap _ χ ≫ _) (hbij.1 ((hB _).1 (Eq.trans ?_ hχ.symm)))
    refine Eq.trans ?_ hψ
    dsimp only
    rw [homotopyCategoryMap_comp, Category.assoc]

/-- The unique induced morphism `π_n(e) : ty ⟶ P.functor tz` in `h(X_{/y})` for a slice pullback
`P` along `e : y ⟶ z`. -/
def sphereHomotopyGroupMap (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {ty : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {tz : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τy : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k) ty)
    (τz : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) tz)
    (hτy : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τy.edge))
    (htz : IsTruncatedObject 0 tz) :
    HomotopyCategory.mk ty ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) tz) :=
  let ψ := (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose
  let hB : Function.Bijective fun χ : HomotopyCategory.mk ty ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) tz) ↦
      homotopyCategoryMap (ArrowsOver.ofSource e) χ ≫ homMk (P.overEdge tz) :=
    (ArrowsOver.bijective_comp (P.overEdge tz) (P.isCartesianEdge_overEdge tz)
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource ty _)
  (Equiv.ofBijective _ hB).symm ψ

/-- The defining equation of `sphereHomotopyGroupMap` in `h(ArrowsOver e)`. -/
theorem sphereHomotopyGroupMap_comp_overEdge (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {ty : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {tz : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τy : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k) ty)
    (τz : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) tz)
    (hτy : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τy.edge))
    (htz : IsTruncatedObject 0 tz) :
    homotopyCategoryMap (ArrowsOver.ofSource e) (homMk τy) ≫
      homotopyCategoryMap (ArrowsOver.ofSource e) (sphereHomotopyGroupMap hX P hQ k τy τz hτy htz) ≫
      homMk (P.overEdge tz) =
    homMk (sphereCotensorOverEdge hQ k) ≫
      homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk τz) := by
  let hB : Function.Bijective fun χ : HomotopyCategory.mk ty ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) tz) ↦
      homotopyCategoryMap (ArrowsOver.ofSource e) χ ≫ homMk (P.overEdge tz) :=
    (ArrowsOver.bijective_comp (P.overEdge tz) (P.isCartesianEdge_overEdge tz)
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource ty _)
  have h1 : homotopyCategoryMap (ArrowsOver.ofSource e) (sphereHomotopyGroupMap hX P hQ k τy τz hτy htz) ≫
      homMk (P.overEdge tz) = (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose :=
    (Equiv.ofBijective _ hB).apply_symm_apply
      (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose
  rw [h1]
  exact (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose_spec.1

/-- The total map `π_n(y) ⟶ π_n(z)` in `hX` underlying `sphereHomotopyGroupMap`: equal to
`(sphereHomotopyGroupMap)_src ≫ P.edge tz` (and independent of `P`). -/
def sphereHomotopyGroupTotalMap (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {ty : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {tz : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τy : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k) ty)
    (τz : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) tz)
    (hτy : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τy.edge))
    (htz : IsTruncatedObject 0 tz) :
    HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) ty) ⟶
      HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) tz) :=
  let ψ := (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose
  have hsrc : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) ty) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) ty := by
    change (ArrowsOver.ofSource e ≫ ArrowsOver.source e).app (op ⦋0⦌) ty = _
    rw [ArrowsOver.ofSource_source]
  have htgt : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) tz) =
      (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) tz := by
    change (ArrowsOver.ofTarget e ≫ ArrowsOver.source e).app (op ⦋0⦌) tz = _
    rw [ArrowsOver.ofTarget_source]
  eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫
    homotopyCategoryMap (ArrowsOver.source e) ψ ≫
    eqToHom (congrArg HomotopyCategory.mk htgt)

/-- `sphereHomotopyGroupMap` followed by `P.edge tz` recovers `sphereHomotopyGroupTotalMap`. -/
theorem sphereHomotopyGroupMap_comp_edge_eq_total (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {ty : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {tz : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τy : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k) ty)
    (τz : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) tz)
    (hτy : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τy.edge))
    (htz : IsTruncatedObject 0 tz) :
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        (sphereHomotopyGroupMap hX P hQ k τy τz hτy htz) ≫
      homMk (P.edge tz) =
    sphereHomotopyGroupTotalMap hX hQ k τy τz hτy htz := by
  let hB : Function.Bijective fun χ : HomotopyCategory.mk ty ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) tz) ↦
      homotopyCategoryMap (ArrowsOver.ofSource e) χ ≫ homMk (P.overEdge tz) :=
    (ArrowsOver.bijective_comp (P.overEdge tz) (P.isCartesianEdge_overEdge tz)
      (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource ty _)
  have hψ : homotopyCategoryMap (ArrowsOver.ofSource e) (sphereHomotopyGroupMap hX P hQ k τy τz hτy htz) ≫
      homMk (P.overEdge tz) = (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose :=
    (Equiv.ofBijective _ hB).apply_symm_apply
      (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose
  unfold sphereHomotopyGroupTotalMap
  dsimp only
  rw [← hψ, homotopyCategoryMap_comp]
  have hMapSource {a b : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
      have ha : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) a) =
          (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) a := by
        change (ArrowsOver.ofSource e ≫ ArrowsOver.source e).app (op ⦋0⦌) a = _
        rw [ArrowsOver.ofSource_source]
      have hb : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) b) =
          (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) b := by
        change (ArrowsOver.ofSource e ≫ ArrowsOver.source e).app (op ⦋0⦌) b = _
        rw [ArrowsOver.ofSource_source]
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
        homotopyCategoryMap (ArrowsOver.source e) (homotopyCategoryMap (ArrowsOver.ofSource e) m) ≫
        eqToHom (congrArg HomotopyCategory.mk hb) =
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map m := by
    intro ha hb
    have hcomp := mapHomotopyCategory_comp_map (ArrowsOver.ofSource e) (ArrowsOver.source e) m
    have hEq {f g : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ X}
        (hfg : f = g) :
        eqToHom (congrArg HomotopyCategory.mk (congrArg (fun r : _ ⟶ X ↦ r.app (op ⦋0⦌) a) hfg).symm) ≫
          homotopyCategoryMap f m ≫
          eqToHom (congrArg HomotopyCategory.mk (congrArg (fun r : _ ⟶ X ↦ r.app (op ⦋0⦌) b) hfg)) =
          homotopyCategoryMap g m := by
      subst hfg
      simp
    have hcomp' : homotopyCategoryMap (ArrowsOver.ofSource e ≫ ArrowsOver.source e) m =
        homotopyCategoryMap (ArrowsOver.source e) (homotopyCategoryMap (ArrowsOver.ofSource e) m) := by
      have : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      obtain ⟨em, rfl⟩ := exists_edge_of_homotopyCategory_hom m
      rfl
    have h1 := hEq (ArrowsOver.ofSource_source e)
    rw [hcomp'] at h1
    exact h1
  have hsrcP : (ArrowsOver.source e).app (op ⦋0⦌)
      ((ArrowsOver.ofSource e).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) tz)) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) tz) := by
    change (ArrowsOver.ofSource e ≫ ArrowsOver.source e).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) tz) = _
    rw [ArrowsOver.ofSource_source]
  have htgtT : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) tz) =
      (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) tz := by
    change (ArrowsOver.ofTarget e ≫ ArrowsOver.source e).app (op ⦋0⦌) tz = _
    rw [ArrowsOver.ofTarget_source]
  have hOverEdge :
      eqToHom (congrArg HomotopyCategory.mk hsrcP.symm) ≫
        homotopyCategoryMap (ArrowsOver.source e) (homMk (P.overEdge tz)) ≫
        eqToHom (congrArg HomotopyCategory.mk htgtT) =
        homMk (P.edge tz) := by
    have hEdgeEq {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
        {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge) :
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
          eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
      subst ha hb
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    exact hEdgeEq hsrcP htgtT (P.overEdge_map_source tz)
  have hsrcY : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) ty) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) ty := by
    change (ArrowsOver.ofSource e ≫ ArrowsOver.source e).app (op ⦋0⦌) ty = _
    rw [ArrowsOver.ofSource_source]
  have hL : homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
      (sphereHomotopyGroupMap hX P hQ k τy τz hτy htz) ≫ homMk (P.edge tz) =
      (eqToHom (congrArg HomotopyCategory.mk hsrcY.symm) ≫
        homotopyCategoryMap (ArrowsOver.source e)
          (homotopyCategoryMap (ArrowsOver.ofSource e) (sphereHomotopyGroupMap hX P hQ k τy τz hτy htz)) ≫
        eqToHom (congrArg HomotopyCategory.mk hsrcP)) ≫
      (eqToHom (congrArg HomotopyCategory.mk hsrcP.symm) ≫
        homotopyCategoryMap (ArrowsOver.source e) (homMk (P.overEdge tz)) ≫
        eqToHom (congrArg HomotopyCategory.mk htgtT)) := by
    rw [hMapSource (sphereHomotopyGroupMap hX P hQ k τy τz hτy htz), hOverEdge]
    rfl
  exact hL.trans (by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

/-- Applying `ArrowsOver.source e` to the defining equation of `sphereHomotopyGroupMap`:
on underlying morphisms in `hX`, `τy` followed by `sphereHomotopyGroupTotalMap` equals
`sphereCotensorApexEdge Q` followed by `τz`. -/
theorem sphereHomotopyGroupTotalMap_comp_τ (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {ty : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {tz : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τy : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k) ty)
    (τz : Edge (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) tz)
    (hτy : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τy.edge))
    (htz : IsTruncatedObject 0 tz) :
    have hy₀ : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫
          Q ≫ arrowEndpoint X 0) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    have hz₀ : (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫
          Q ≫ arrowEndpoint X 1) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    homMk (τy.map (simplicialOvercategoryProjection (SSet.const y))) ≫
      sphereHomotopyGroupTotalMap hX hQ k τy τz hτy htz =
    eqToHom (congrArg HomotopyCategory.mk hy₀) ≫
      homMk (sphereCotensorApexEdge Q) ≫
      eqToHom (congrArg HomotopyCategory.mk hz₀.symm) ≫
      homMk (τz.map (simplicialOvercategoryProjection (SSet.const z))) := by
  intro hy₀ hz₀
  let ψ := (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose
  have hψ : homotopyCategoryMap (ArrowsOver.ofSource e) (homMk τy) ≫ ψ =
      homMk (sphereCotensorOverEdge hQ k) ≫ homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk τz) :=
    (existsUnique_sphereHomotopyGroupOverEdge hX hQ k τy τz hτy htz).choose_spec.1
  have hS := congrArg (homotopyCategoryMap (ArrowsOver.source e)) hψ
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp] at hS
  have hEdgeEq {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
      {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge) :
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
    subst ha hb
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
  have hSrcY : (ArrowsOver.source e).app (op ⦋0⦌)
      ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k)) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k) := by
    change (ArrowsOver.ofSource e ≫ ArrowsOver.source e).app (op ⦋0⦌) _ = _
    rw [ArrowsOver.ofSource_source]
  have hSrcTy : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌) ty) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) ty := by
    change (ArrowsOver.ofSource e ≫ ArrowsOver.source e).app (op ⦋0⦌) ty = _
    rw [ArrowsOver.ofSource_source]
  have hTgtZ : (ArrowsOver.source e).app (op ⦋0⦌)
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k)) =
      (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k) := by
    change (ArrowsOver.ofTarget e ≫ ArrowsOver.source e).app (op ⦋0⦌) _ = _
    rw [ArrowsOver.ofTarget_source]
  have hTgtTz : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) tz) =
      (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) tz := by
    change (ArrowsOver.ofTarget e ≫ ArrowsOver.source e).app (op ⦋0⦌) tz = _
    rw [ArrowsOver.ofTarget_source]
  have hτy_eq :
      eqToHom (congrArg HomotopyCategory.mk hSrcY.symm) ≫
      homotopyCategoryMap (ArrowsOver.source e) (homotopyCategoryMap (ArrowsOver.ofSource e) (homMk τy)) ≫
      eqToHom (congrArg HomotopyCategory.mk hSrcTy) =
      homMk (τy.map (simplicialOvercategoryProjection (SSet.const y))) := by
    change eqToHom (congrArg HomotopyCategory.mk hSrcY.symm) ≫
      homMk ((τy.map (ArrowsOver.ofSource e)).map (ArrowsOver.source e)) ≫
      eqToHom (congrArg HomotopyCategory.mk hSrcTy) = _
    refine hEdgeEq hSrcY hSrcTy ?_
    change ((ArrowsOver.ofSource e ≫ ArrowsOver.source e).app (op ⦋1⦌) τy.edge) = _
    rw [ArrowsOver.ofSource_source]
    rfl
  have hτz_eq :
      eqToHom (congrArg HomotopyCategory.mk hTgtZ.symm) ≫
      homotopyCategoryMap (ArrowsOver.source e) (homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk τz)) ≫
      eqToHom (congrArg HomotopyCategory.mk hTgtTz) =
      homMk (τz.map (simplicialOvercategoryProjection (SSet.const z))) := by
    change eqToHom (congrArg HomotopyCategory.mk hTgtZ.symm) ≫
      homMk ((τz.map (ArrowsOver.ofTarget e)).map (ArrowsOver.source e)) ≫
      eqToHom (congrArg HomotopyCategory.mk hTgtTz) = _
    refine hEdgeEq hTgtZ hTgtTz ?_
    change ((ArrowsOver.ofTarget e ≫ ArrowsOver.source e).app (op ⦋1⦌) τz.edge) = _
    rw [ArrowsOver.ofTarget_source]
    rfl
  have hApex_eq :
      eqToHom (congrArg HomotopyCategory.mk (hSrcY.trans hy₀).symm) ≫
      homotopyCategoryMap (ArrowsOver.source e) (homMk (sphereCotensorOverEdge hQ k)) ≫
      eqToHom (congrArg HomotopyCategory.mk (hTgtZ.trans hz₀)) =
      homMk (sphereCotensorApexEdge Q) := by
    change eqToHom (congrArg HomotopyCategory.mk (hSrcY.trans hy₀).symm) ≫
      homMk ((sphereCotensorOverEdge hQ k).map (ArrowsOver.source e)) ≫
      eqToHom (congrArg HomotopyCategory.mk (hTgtZ.trans hz₀)) = _
    refine hEdgeEq (hSrcY.trans hy₀) (hTgtZ.trans hz₀) ?_
    exact (isSquareWithSides_sphereCotensorSquare hQ k).overEdge_map_source
  unfold sphereHomotopyGroupTotalMap
  dsimp only
  rw [← hτy_eq, ← hτz_eq, ← hApex_eq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hLHS :
      eqToHom (congrArg HomotopyCategory.mk hSrcY.symm) ≫
      homotopyCategoryMap (ArrowsOver.source e) (homotopyCategoryMap (ArrowsOver.ofSource e) (homMk τy)) ≫
      homotopyCategoryMap (ArrowsOver.source e) ψ ≫
      eqToHom (congrArg HomotopyCategory.mk hTgtTz) =
      eqToHom (congrArg HomotopyCategory.mk hSrcY.symm) ≫
      (homotopyCategoryMap (ArrowsOver.source e) (homotopyCategoryMap (ArrowsOver.ofSource e) (homMk τy)) ≫
        homotopyCategoryMap (ArrowsOver.source e) ψ) ≫
      eqToHom (congrArg HomotopyCategory.mk hTgtTz) := by simp only [Category.assoc]
  change eqToHom (congrArg HomotopyCategory.mk hSrcY.symm) ≫
      homotopyCategoryMap (ArrowsOver.source e) (homotopyCategoryMap (ArrowsOver.ofSource e) (homMk τy)) ≫
      homotopyCategoryMap (ArrowsOver.source e) ψ ≫
      eqToHom (congrArg HomotopyCategory.mk hTgtTz) = _
  rw [hLHS, hS]
  simp only [Category.assoc]

/-! ### Canonical cone comparisons and homotopy invariance of `π_n(e)` -/

/-- Unique isomorphism between two limit cones on the same diagram `d : S ⟶ C` in
`h(C_{/d})`. -/
def limitConeIso {C S : SSet.{u}} [C.Quasicategory] {d : S ⟶ C}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = d) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = d) (hlim₂ : IsLimitDiagram q₂) :
    HomotopyCategory.mk (coneSliceVertex q₁ hq₁) ≅ HomotopyCategory.mk (coneSliceVertex q₂ hq₂) := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  have t₁ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim₁ hq₁))).isTerminal_homotopyCategory.some
  have t₂ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim₂ hq₂))).isTerminal_homotopyCategory.some
  exact t₁.uniqueUpToIso t₂

private theorem simplicialOvercategoryProjection_coneSliceVertex {C S : SSet.{u}} {d : S ⟶ C}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = d) :
    (simplicialOvercategoryProjection d).app (op ⦋0⦌) (coneSliceVertex q hq) =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q) := by
  have h1 := SSet.yonedaEquiv_symm_comp (coneSliceVertex q hq) (simplicialOvercategoryProjection d)
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [Equiv.apply_symm_apply, simplicialOvercategoryProjection_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val, coneSliceVertex, Equiv.apply_symm_apply] at h2
  exact h2.symm

private def homotopyCategoryMapIso {C D : SSet.{u}} (f : C ⟶ D) {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (f.app (op ⦋0⦌) y) where
  hom := homotopyCategoryMap f e.hom
  inv := homotopyCategoryMap f e.inv
  hom_inv_id := by rw [← homotopyCategoryMap_comp, e.hom_inv_id]; exact (SSet.mapHomotopyCategory f).map_id _
  inv_hom_id := by rw [← homotopyCategoryMap_comp, e.inv_hom_id]; exact (SSet.mapHomotopyCategory f).map_id _

/-- Underlying apex isomorphism `apex(q₁) ≅ apex(q₂)` in `hC` induced by `limitConeIso`. -/
def limitConeApexIso {C S : SSet.{u}} [C.Quasicategory] {d : S ⟶ C}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = d) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = d) (hlim₂ : IsLimitDiagram q₂) :
    HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₁)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₂)) :=
  eqToIso (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_coneSliceVertex q₁ hq₁).symm) ≪≫
    homotopyCategoryMapIso (simplicialOvercategoryProjection d)
      (limitConeIso hq₁ hlim₁ hq₂ hlim₂) ≪≫
    eqToIso (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_coneSliceVertex q₂ hq₂))

/-- Canonical isomorphism `cotensorEvaluation q₁ hq₁ k ≅ cotensorEvaluation q₂ hq₂ k` in `h(C_{/y})`
induced by `limitConeIso` via `constantSliceRestrict y (SSet.const k)`. -/
def cotensorComparisonIso {C S : SSet.{u}} [C.Quasicategory] {y : C _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂)
    (k : S _⦋0⦌) :
    HomotopyCategory.mk (cotensorEvaluation q₁ hq₁ k) ≅
      HomotopyCategory.mk (cotensorEvaluation q₂ hq₂ k) :=
  let r := constantSliceRestrict y (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
  eqToIso (congrArg HomotopyCategory.mk
      (constantSliceRestrict_coneSliceVertex (SSet.const k) hq₁).symm) ≪≫
    homotopyCategoryMapIso r (limitConeIso hq₁ hlim₁ hq₂ hlim₂) ≪≫
    eqToIso (congrArg HomotopyCategory.mk
      (constantSliceRestrict_coneSliceVertex (SSet.const k) hq₂))

/-- `limitConeApexIso` is the projection of `cotensorComparisonIso` to `hC`. -/
theorem cotensorComparisonIso_projection {C S : SSet.{u}} [C.Quasicategory] {y : C _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂)
    (k : S _⦋0⦌) :
    have h1 : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
        (cotensorEvaluation q₁ hq₁ k) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₁) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    have h2 : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
        (cotensorEvaluation q₂ hq₂ k) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₂) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    eqToHom (congrArg HomotopyCategory.mk h1.symm) ≫
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
        (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ k).hom ≫
      eqToHom (congrArg HomotopyCategory.mk h2) =
    (limitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom := by
  intro h1 h2
  let r := constantSliceRestrict y (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
  have hcomp : r ≫ simplicialOvercategoryProjection (SSet.const y) =
      simplicialOvercategoryProjection (SSet.const y : S ⟶ C) :=
    simplicialOvercategoryRestrict_projection _ _
  have : (simplicialOvercategory (SSet.const y : S ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨em, hem⟩ : ∃ em : Edge (coneSliceVertex q₁ hq₁) (coneSliceVertex q₂ hq₂),
      homMk em = (limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom :=
    exists_edge_of_homotopyCategory_hom (limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom
  have hEdgeEq {a a' b b' : C _⦋0⦌} (ha : a = a') (hb : b = b')
      {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge) :
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
    subst ha hb
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
  have hcomp0_1 : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
      (r.app (op ⦋0⦌) (coneSliceVertex q₁ hq₁)) =
      (simplicialOvercategoryProjection (SSet.const y : S ⟶ C)).app (op ⦋0⦌)
        (coneSliceVertex q₁ hq₁) := by
    change (r ≫ simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) _ = _
    rw [hcomp]
  have hcomp0_2 : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
      (r.app (op ⦋0⦌) (coneSliceVertex q₂ hq₂)) =
      (simplicialOvercategoryProjection (SSet.const y : S ⟶ C)).app (op ⦋0⦌)
        (coneSliceVertex q₂ hq₂) := by
    change (r ≫ simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) _ = _
    rw [hcomp]
  have hmid :
      eqToHom (congrArg HomotopyCategory.mk hcomp0_1.symm) ≫
      homMk ((em.map r).map (simplicialOvercategoryProjection (SSet.const y))) ≫
      eqToHom (congrArg HomotopyCategory.mk hcomp0_2) =
      homMk (em.map (simplicialOvercategoryProjection (SSet.const y : S ⟶ C))) := by
    refine hEdgeEq hcomp0_1 hcomp0_2 ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋1⦌)) em.edge
  have hEqToHomMap {A B : SSet.{u}} (f : A ⟶ B) {a b : A _⦋0⦌} (hab : a = b) :
      homotopyCategoryMap f (eqToHom (congrArg HomotopyCategory.mk hab)) =
        eqToHom (congrArg HomotopyCategory.mk (congrArg (f.app (op ⦋0⦌)) hab)) := by
    subst hab
    rw [eqToHom_refl, eqToHom_refl]
    exact (SSet.mapHomotopyCategory f).map_id _
  have hProj_eq :
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
        (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ k).hom =
      eqToHom (congrArg HomotopyCategory.mk
        (congrArg ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌))
          (constantSliceRestrict_coneSliceVertex (SSet.const k) hq₁).symm)) ≫
      homMk ((em.map r).map (simplicialOvercategoryProjection (SSet.const y))) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (congrArg ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌))
          (constantSliceRestrict_coneSliceVertex (SSet.const k) hq₂))) := by
    dsimp only [cotensorComparisonIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
    rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, ← hem]
    congr 1
    · exact hEqToHomMap (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
        (constantSliceRestrict_coneSliceVertex (SSet.const k) hq₁).symm
    · congr 1
      exact hEqToHomMap (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
        (constantSliceRestrict_coneSliceVertex (SSet.const k) hq₂)
  rw [hProj_eq]
  dsimp only [limitConeApexIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
  rw [← hem]
  change eqToHom _ ≫ (eqToHom _ ≫
      homMk ((em.map r).map (simplicialOvercategoryProjection (SSet.const y))) ≫
      eqToHom _) ≫ eqToHom _ =
    eqToHom _ ≫ homMk (em.map (simplicialOvercategoryProjection (SSet.const y : S ⟶ C))) ≫ eqToHom _
  have hWrap {x₁ x₂ x₃ y₁ y₂ y₃ : C.HomotopyCategory}
      (ha₁ : x₁ = x₂) (ha₂ : x₂ = x₃) (hb₁ : y₁ = y₂) (hb₂ : y₂ = y₃) (f : x₃ ⟶ y₁) :
      eqToHom ha₁ ≫ (eqToHom ha₂ ≫ f ≫ eqToHom hb₁) ≫ eqToHom hb₂ =
        eqToHom (ha₁.trans ha₂) ≫ f ≫ eqToHom (hb₁.trans hb₂) := by
    subst ha₁ ha₂ hb₁ hb₂
    simp
  rw [← hmid]
  refine (hWrap _ _ _ _ _).trans ?_
  exact (hWrap _ _ _ _ _).symm

/-- `limitConeApexIso` respects transitivity and reflexivity. -/
theorem limitConeApexIso_trans {C S : SSet.{u}} [C.Quasicategory] {d : S ⟶ C}
    {q₁ q₂ q₃ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = d) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = d) (hlim₂ : IsLimitDiagram q₂)
    (hq₃ : simplicialJoinInr _ _ ≫ q₃ = d) (hlim₃ : IsLimitDiagram q₃) :
    (limitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom ≫ (limitConeApexIso hq₂ hlim₂ hq₃ hlim₃).hom =
      (limitConeApexIso hq₁ hlim₁ hq₃ hlim₃).hom := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  have t₃ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim₃ hq₃))).isTerminal_homotopyCategory.some
  have hcomp : (limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom ≫ (limitConeIso hq₂ hlim₂ hq₃ hlim₃).hom =
      (limitConeIso hq₁ hlim₁ hq₃ hlim₃).hom := t₃.hom_ext _ _
  dsimp only [limitConeApexIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (homotopyCategoryMap _ _), ← homotopyCategoryMap_comp, hcomp]

theorem limitConeApexIso_refl {C S : SSet.{u}} [C.Quasicategory] {d : S ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = d) (hlim : IsLimitDiagram q) :
    (limitConeApexIso hq hlim hq hlim).hom = 𝟙 _ := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  have t := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim hq))).isTerminal_homotopyCategory.some
  have hid : (limitConeIso hq hlim hq hlim).hom = 𝟙 _ := t.hom_ext _ _
  dsimp only [limitConeApexIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
  rw [hid]
  have hid_map : homotopyCategoryMap (simplicialOvercategoryProjection d)
      (𝟙 (HomotopyCategory.mk (coneSliceVertex q hq))) = 𝟙 _ :=
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection d)).map_id _
  rw [hid_map, Category.id_comp, eqToHom_trans, eqToHom_refl]

private theorem arrowVertexEdge_eq_evaluatedEdge {C : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    arrowVertexEdge v = LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v :=
  SSet.Edge.ext ((arrowVertexEdge_edge_eq v).trans
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v).symm)

private theorem arrow_square {C : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (F : Edge v w) :
    homMk (arrowVertexEdge v) ≫ homMk (F.map (arrowEndpoint C 1)) =
      homMk (F.map (arrowEndpoint C 0)) ≫ homMk (arrowVertexEdge w) := by
  have h := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality
    (homMk F)
  simp only [SSet.mapHomotopyCategory_map_homMk] at h
  rw [arrowVertexEdge_eq_evaluatedEdge, arrowVertexEdge_eq_evaluatedEdge]
  exact h.symm

/-- Two limit arrow cones `Q₁, Q₂` over the same edge `e : y ⟶ z` induce the exact same apex map
in `hX` after conjugating by `limitConeApexIso`. -/
theorem sphereCotensorApexEdge_natural {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q₁ Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e))
    (hlim₁ : IsLimitDiagram Q₁)
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1)) :
    homMk (sphereCotensorApexEdge Q₁) ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁
        (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁).hom =
    (limitConeApexIso (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀
        (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
      homMk (sphereCotensorApexEdge Q₂) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (simplicialOvercategory (SSet.const (arrowVertexOfEdge e) :
    (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const z : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨em, hem⟩ : ∃ em : Edge (coneSliceVertex Q₁ hQ₁) (coneSliceVertex Q₂ hQ₂),
      homMk em = (limitConeIso hQ₁ hlim₁ hQ₂ hlim₂).hom :=
    exists_edge_of_homotopyCategory_hom (limitConeIso hQ₁ hlim₁ hQ₂ hlim₂).hom
  let v₁ : Arr _⦋0⦌ :=
    (simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e))).app (op ⦋0⦌)
      (coneSliceVertex Q₁ hQ₁)
  let v₂ : Arr _⦋0⦌ :=
    (simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e))).app (op ⦋0⦌)
      (coneSliceVertex Q₂ hQ₂)
  let F : Edge v₁ v₂ :=
    em.map (simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e)))
  have hF_sq : homMk (arrowVertexEdge v₁) ≫ homMk (F.map (arrowEndpoint X 1)) =
      homMk (F.map (arrowEndpoint X 0)) ≫ homMk (arrowVertexEdge v₂) :=
    arrow_square F
  have hSrc₁ : v₁ = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₁) :=
    simplicialOvercategoryProjection_coneSliceVertex Q₁ hQ₁
  have hTgt₂ : v₂ = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₂) :=
    simplicialOvercategoryProjection_coneSliceVertex Q₂ hQ₂
  have hproj (i : Fin 2) {x : X _⦋0⦌}
      (hx : (arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e) = x)
      (h₁ : simplicialJoinInr _ _ ≫ (Q₁ ≫ arrowEndpoint X i) = SSet.const x)
      (hl₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X i))
      (h₂ : simplicialJoinInr _ _ ≫ (Q₂ ≫ arrowEndpoint X i) = SSet.const x)
      (hl₂ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X i)) :
      have hsrc : (arrowEndpoint X i).app (op ⦋0⦌) v₁ =
          SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₁ ≫ arrowEndpoint X i) := by
        rw [hSrc₁, ← SSet.yonedaEquiv_comp, Category.assoc]
      have htgt : (arrowEndpoint X i).app (op ⦋0⦌) v₂ =
          SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₂ ≫ arrowEndpoint X i) := by
        rw [hTgt₂, ← SSet.yonedaEquiv_comp, Category.assoc]
      eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫
        homMk (F.map (arrowEndpoint X i)) ≫
        eqToHom (congrArg HomotopyCategory.mk htgt) =
      (limitConeApexIso h₁ hl₁ h₂ hl₂).hom := by
    intro hsrc htgt
    let : (simplicialOvercategory (SSet.const x : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let post := simplicialOvercategoryPostcomp
      (SSet.const (arrowVertexOfEdge e) : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr) (arrowEndpoint X i)
    have hbase : (SSet.const (arrowVertexOfEdge e) : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr) ≫
        arrowEndpoint X i = SSet.const x := by
      rw [SSet.const_comp, hx]
    let eqIso := eqToIso (congrArg simplicialOvercategory hbase)
    let Φ := post ≫ eqIso.hom
    have hΦ_v {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr}
        (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
        (hQi : simplicialJoinInr _ _ ≫ (Q ≫ arrowEndpoint X i) = SSet.const x) :
        Φ.app (op ⦋0⦌) (coneSliceVertex Q hQ) = coneSliceVertex (Q ≫ arrowEndpoint X i) hQi := by
      have key {d₁ d₂ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X} (hd : d₁ = d₂)
          (Q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X)
          (hQ'₁ : simplicialJoinInr _ _ ≫ Q' = d₁) (hQ'₂ : simplicialJoinInr _ _ ≫ Q' = d₂) :
          (eqToIso (congrArg simplicialOvercategory hd)).hom.app (op ⦋0⦌)
            (coneSliceVertex Q' hQ'₁) = coneSliceVertex Q' hQ'₂ := by
        subst hd
        rfl
      have hpost : post.app (op ⦋0⦌) (coneSliceVertex Q hQ) =
          coneSliceVertex (Q ≫ arrowEndpoint X i) (by rw [← Category.assoc, hQ]) := by
        apply (simplicialOvercategoryVertexEquiv _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
          simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
          coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (eqIso.hom.app (op ⦋0⦌)) (post.app (op ⦋0⦌) (coneSliceVertex Q hQ)) = _
      rw [hpost]
      exact key hbase _ _ _
    have hΦ_proj : Φ ≫ simplicialOvercategoryProjection (SSet.const x) =
        simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e)) ≫ arrowEndpoint X i := by
      have key {d₁ d₂ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X} (hd : d₁ = d₂) :
          (eqToIso (congrArg simplicialOvercategory hd)).hom ≫
            simplicialOvercategoryProjection d₂ = simplicialOvercategoryProjection d₁ := by
        subst hd; simp
      dsimp only [Φ, eqIso]
      rw [Category.assoc, key hbase, simplicialOvercategoryPostcomp_projection]
    have t₂ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hl₂ h₂))).isTerminal_homotopyCategory.some
    have hΦ_eq : homMk ((em.map Φ).ofEq (hΦ_v hQ₁ h₁) (hΦ_v hQ₂ h₂)) =
        (limitConeIso h₁ hl₁ h₂ hl₂).hom := t₂.hom_ext _ _
    dsimp only [limitConeApexIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
    rw [← hΦ_eq]
    have hedge : (F.map (arrowEndpoint X i)).edge =
        (((em.map Φ).ofEq (hΦ_v hQ₁ h₁) (hΦ_v hQ₂ h₂)).map
          (simplicialOvercategoryProjection (SSet.const x))).edge := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ_proj (op ⦋1⦌)) em.edge
      exact h1.symm
    have hEq2 {a₁ a₂ b₁ b₂ c₁ c₂ : X _⦋0⦌} (ha : a₁ = c₁) (ha' : a₂ = c₁)
        (hb : b₁ = c₂) (hb' : b₂ = c₂) {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂}
        (he : e₁.edge = e₂.edge) :
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
          eqToHom (congrArg HomotopyCategory.mk hb) =
        eqToHom (congrArg HomotopyCategory.mk ha'.symm) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb') := by
      subst ha ha' hb hb'
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    exact hEq2 hsrc (simplicialOvercategoryProjection_coneSliceVertex _ h₁)
      htgt (simplicialOvercategoryProjection_coneSliceVertex _ h₂) hedge
  have h0 := hproj 0 (arrowVertexOfEdge_endpoint_zero e) (sphereCotensorArrowCone_base_zero hQ₁)
    hlim₁₀ (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀
  have h1 := hproj 1 (arrowVertexOfEdge_endpoint_one e) (sphereCotensorArrowCone_base_one hQ₁)
    hlim₁₁ (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁
  rw [← h0, ← h1]
  have hSquareAligned {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : X _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      {ab : Edge a₁ b₁} {ab' : Edge a₂ b₂} (hab : ab.edge = ab'.edge)
      {bd : Edge b₁ d₁} {ac : Edge a₁ c₁} {cd : Edge c₁ d₁} {cd' : Edge c₂ d₂}
      (hcd : cd.edge = cd'.edge)
      (hsq : homMk ab ≫ homMk bd = homMk ac ≫ homMk cd) :
      homMk ab' ≫ (eqToHom (congrArg HomotopyCategory.mk hb.symm) ≫ homMk bd ≫
        eqToHom (congrArg HomotopyCategory.mk hd)) =
      (eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk ac ≫
        eqToHom (congrArg HomotopyCategory.mk hc)) ≫ homMk cd' := by
    subst ha hb hc hd
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← Edge.ext hab, ← Edge.ext hcd]
    exact hsq
  have ha_eq : (arrowEndpoint X 0).app (op ⦋0⦌) v₁ =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₁ ≫ arrowEndpoint X 0) := by
    rw [hSrc₁, ← SSet.yonedaEquiv_comp, Category.assoc]
  have hb_eq : (arrowEndpoint X 1).app (op ⦋0⦌) v₁ =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₁ ≫ arrowEndpoint X 1) := by
    rw [hSrc₁, ← SSet.yonedaEquiv_comp, Category.assoc]
  have hc_eq : (arrowEndpoint X 0).app (op ⦋0⦌) v₂ =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₂ ≫ arrowEndpoint X 0) := by
    rw [hTgt₂, ← SSet.yonedaEquiv_comp, Category.assoc]
  have hd_eq : (arrowEndpoint X 1).app (op ⦋0⦌) v₂ =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₂ ≫ arrowEndpoint X 1) := by
    rw [hTgt₂, ← SSet.yonedaEquiv_comp, Category.assoc]
  exact hSquareAligned ha_eq hb_eq hc_eq hd_eq
    (congrArg (fun v ↦ (arrowVertexEdge v).edge) hSrc₁)
    (congrArg (fun v ↦ (arrowVertexEdge v).edge) hTgt₂)
    hF_sq

private theorem pre_delta_comp_arrowEndpoint {X : SSet.{u}} (j : Fin 3) (i : Fin 2) :
    (MonoidalClosed.pre (stdSimplex.δ j)).app X ≫ arrowEndpoint X i =
      evalAtVertex ((stdSimplex.δ j).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) X := by
  have harrow_eval : arrowEndpoint X i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) X := by
    have h1 : evalAtVertex (stdSimplex.obj₀Equiv.symm i) X =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
          (ihom.ev (Δ[1] : SSet.{u})).app X := by
      simpa only [Category.id_comp, uncurry_id_eq_ev] using
        comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X))
    rw [h1, LeanFormalizations.Quasicategories.arrowEndpoint]
    rfl
  rw [harrow_eval, comp_evalAtVertex, uncurry_pre, ← Category.assoc]
  have hpt : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 ((ihom (Δ[2] : SSet.{u})).obj X)) ≫
      (stdSimplex.δ j ▷ (ihom (Δ[2] : SSet.{u})).obj X) =
      lift (SSet.const ((stdSimplex.δ j).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  rw [hpt, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

private theorem functionSpaceVertexEquiv_eq_unitHomEquiv {X : SSet.{u}}
    (w : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) X w =
      (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj X)) (curry' w) := by
  simp only [SSet.functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, SSet.yonedaEquiv_comp]
  rfl

private theorem arrowVertexEquiv_functionSpaceVertexEquiv {X : SSet.{u}}
    (w : (Δ[1] : SSet.{u}) ⟶ X) :
    arrowVertexEquiv X (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) X w) = w := by
  rw [functionSpaceVertexEquiv_eq_unitHomEquiv]
  dsimp only [arrowVertexEquiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  exact uncurry'_curry' w

private theorem functionSpaceVertexEquiv_eq_arrowVertexOfEdge {X : SSet.{u}} {a b : X _⦋0⦌}
    (ej : Edge a b) :
    SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) X (SSet.yonedaEquiv.symm ej.edge) =
      arrowVertexOfEdge ej := by
  rw [arrowVertexOfEdge_eq, functionSpaceVertexEquiv_eq_unitHomEquiv]

private theorem sphereCotensorApexEdge_id_eq {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {y : X _⦋0⦌}
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = SSet.const y) (hlimy : IsLimitDiagram qy)
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge (Edge.id y)))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1)) :
    (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
      homMk (sphereCotensorApexEdge Q₂) =
    (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁).hom := by
  let constArrow : X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    curry (snd (Δ[1] : SSet.{u + 1}) X)
  have hconstArrow_eval (i : Fin 2) : constArrow ≫ arrowEndpoint X i = 𝟙 X := by
    dsimp only [constArrow]
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  have hconstArrow_vertex (v : X _⦋0⦌) :
      constArrow.app (op ⦋0⦌) v = arrowVertexOfEdge (Edge.id v) := by
    rw [arrowVertexOfEdge_eq]
    have hunit : (SSet.unitHomEquiv X).symm v ≫ constArrow =
        curry' (SSet.yonedaEquiv.symm (Edge.id v).edge) := by
      dsimp only [constArrow]
      rw [← curry_natural_left, whiskerLeft_snd]
      apply uncurry_injective
      rw [uncurry_curry, curry', uncurry_curry]
      have hconst : (SSet.yonedaEquiv.symm (Edge.id v).edge : (Δ[1] : SSet.{u + 1}) ⟶ X) =
          SSet.const v := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change X.map (SimplexCategory.σ (0 : Fin 1)).op v =
          X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
        exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map φ.op v)
          (Subsingleton.elim _ _)
      rw [hconst]
      ext ⟨k⟩ ⟨a, b⟩
      rfl
    have hcomp := congrArg (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X)) hunit
    change constArrow.app (op ⦋0⦌) ((SSet.unitHomEquiv X) ((SSet.unitHomEquiv X).symm v)) = _ at hcomp
    rwa [Equiv.apply_symm_apply] at hcomp
  let Qid : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X := qy ≫ constArrow
  have hQid_base : simplicialJoinInr _ _ ≫ Qid = SSet.const (arrowVertexOfEdge (Edge.id y)) := by
    dsimp only [Qid]
    rw [← Category.assoc, hqy, SSet.const_comp, hconstArrow_vertex]
  have hQid_0 : Qid ≫ arrowEndpoint X 0 = qy := by
    dsimp only [Qid]; rw [Category.assoc, hconstArrow_eval 0, Category.comp_id]
  have hQid_1 : Qid ≫ arrowEndpoint X 1 = qy := by
    dsimp only [Qid]; rw [Category.assoc, hconstArrow_eval 1, Category.comp_id]
  have hQid_lim0 : IsLimitDiagram (Qid ≫ arrowEndpoint X 0) := hQid_0.symm ▸ hlimy
  have hQid_lim1 : IsLimitDiagram (Qid ≫ arrowEndpoint X 1) := hQid_1.symm ▸ hlimy
  have hQid_lim : IsLimitDiagram Qid := isLimitDiagram_functor_of_pointwise Qid fun a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact hQid_lim0
    · exact hQid_lim1
  have hQid_apex : (sphereCotensorApexEdge Qid).edge =
      (Edge.id (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy))).edge := by
    change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy ≫ constArrow))).edge = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hconstArrow_vertex, arrowVertexEdge_edge_eq,
      ← functionSpaceVertexEquiv_eq_arrowVertexOfEdge, arrowVertexEquiv_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply]
  have hQid_id : homMk (sphereCotensorApexEdge Qid) =
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hQid_0) ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hQid_1.symm) := by
    have hEqId {a b c : X _⦋0⦌} (ha : a = c) (hb : b = c) {f : Edge a b}
        (hf : f.edge = (Edge.id c).edge) :
        homMk f = eqToHom (congrArg HomotopyCategory.mk ha) ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      subst ha hb
      rw [eqToHom_refl, Category.id_comp, Edge.ext hf, HomotopyCategory.homMk_id]
    exact hEqId (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hQid_0)
      (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hQid_1) hQid_apex
  have hIsoEq {a : X _⦋0⦌} {q q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
      (heq : q = q') (hq : simplicialJoinInr _ _ ≫ q = SSet.const a) (hl : IsLimitDiagram q)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const a) (hl' : IsLimitDiagram q') :
      (limitConeApexIso hq hl hq' hl').hom =
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) heq) := by
    subst heq
    rw [limitConeApexIso_refl, eqToHom_refl]
  have hR2_eq := sphereCotensorApexEdge_natural hQid_base hQid_lim hQid_lim0 hQid_lim1
    hQ₂ hlim₂ hlim₂₀ hlim₂₁
  have hA : (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQid_base) hQid_lim0).hom ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_zero hQid_base) hQid_lim0
        (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom =
      (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom :=
    limitConeApexIso_trans _ _ _ _ _ _
  have hB : (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_one hQid_base) hQid_lim1).hom ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hQid_base) hQid_lim1
        (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁).hom =
      (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁).hom :=
    limitConeApexIso_trans _ _ _ _ _ _
  rw [← hA, Category.assoc, ← hR2_eq, hQid_id,
    hIsoEq hQid_0.symm hqy hlimy (sphereCotensorArrowCone_base_zero hQid_base) hQid_lim0,
    ← hB, hIsoEq hQid_1.symm hqy hlimy (sphereCotensorArrowCone_base_one hQid_base) hQid_lim1]
  simp only [Category.assoc, eqToHom_trans_assoc]

private theorem limitConeApexIso_sphereCotensor_eq {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {y z : X _⦋0⦌} {e : Edge y z}
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = SSet.const y) (hlimy : IsLimitDiagram qy)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
    (hqz : simplicialJoinInr _ _ ≫ qz = SSet.const z) (hlimz : IsLimitDiagram qz)
    {Q₁ Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e))
    (hlim₁ : IsLimitDiagram Q₁)
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1)) :
    (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
      homMk (sphereCotensorApexEdge Q₂) ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁ hqz hlimz).hom =
    (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀).hom ≫
      homMk (sphereCotensorApexEdge Q₁) ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁ hqz hlimz).hom := by
  have hNat := sphereCotensorApexEdge_natural hQ₁ hlim₁ hlim₁₀ hlim₁₁ hQ₂ hlim₂ hlim₂₀ hlim₂₁
  calc
    _ = ((limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀).hom ≫
          (limitConeApexIso (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀
            (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom) ≫
        homMk (sphereCotensorApexEdge Q₂) ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁ hqz hlimz).hom := by
      rw [limitConeApexIso_trans]
    _ = (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀).hom ≫
        ((limitConeApexIso (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀
            (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
          homMk (sphereCotensorApexEdge Q₂)) ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁ hqz hlimz).hom := by
      simp only [Category.assoc]
    _ = (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀).hom ≫
        (homMk (sphereCotensorApexEdge Q₁) ≫
          (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁
            (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁).hom) ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁ hqz hlimz).hom := by
      rw [hNat]
    _ = _ := by
      simp only [Category.assoc, limitConeApexIso_trans]

/-- Helper: given a `2`-simplex `s : X _⦋2⦌` and three edges whose underlying `1`-simplices are
`X.δ 2 s`, `X.δ 0 s`, and `X.δ 1 s`, their `homMk` morphisms form a commutative triangle in `hX`
up to `eqToHom` on the vertices. -/
private theorem homMk_triangle_of_simplex {X : SSet.{u}} [X.Quasicategory] (s : X _⦋2⦌)
    {a₁ a₂ b₁ b₂ c₁ c₂ : X _⦋0⦌}
    (f₁ : Edge a₁ b₁) (g₁ : Edge b₂ c₁) (k₁ : Edge a₂ c₂)
    (hf : f₁.edge = X.δ 2 s) (hg : g₁.edge = X.δ 0 s) (hk : k₁.edge = X.δ 1 s)
    (hb : b₁ = b₂) (ha : a₁ = a₂) (hc : c₂ = c₁) :
    homMk f₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) ≫ homMk g₁ =
      eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk k₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hc) := by
  let e2' : Edge (X.δ 1 (X.δ 2 s)) (X.δ 0 (X.δ 2 s)) := Edge.mk' (X.δ 2 s)
  let e0' : Edge (X.δ 0 (X.δ 2 s)) (X.δ 0 (X.δ 0 s)) :=
    Edge.mk (X.δ 0 s)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ X (show (0 : Fin 2) ≤ 1 by decide)) s).symm rfl
  let e1' : Edge (X.δ 1 (X.δ 2 s)) (X.δ 0 (X.δ 0 s)) :=
    Edge.mk (X.δ 1 s)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ X (show (1 : Fin 2) ≤ 1 by decide)) s).symm
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ X (show (0 : Fin 2) ≤ 0 by decide)) s)
  have hcomp' : homMk e2' ≫ homMk e0' = homMk e1' :=
    HomotopyCategory.homMk_comp_homMk ⟨s, rfl, rfl, rfl⟩
  have ha₁ : a₁ = X.δ 1 (X.δ 2 s) := f₁.src_eq.symm.trans (congrArg (X.δ 1) hf)
  have hb₁ : b₁ = X.δ 0 (X.δ 2 s) := f₁.tgt_eq.symm.trans (congrArg (X.δ 0) hf)
  have hc₁ : c₁ = X.δ 0 (X.δ 0 s) := g₁.tgt_eq.symm.trans (congrArg (X.δ 0) hg)
  subst ha hb hc ha₁ hb₁ hc₁
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    show f₁ = e2' from Edge.ext hf, show g₁ = e0' from Edge.ext hg,
    show k₁ = e1' from Edge.ext hk]
  exact hcomp'

/-- Homotopy invariance of the sphere-cotensor apex map in `hX`: if `e₁, e₂ : Edge y z` satisfy
`homMk e₁ = homMk e₂`, then for any limit cones `q_y` on `const y` and `q_z` on `const z` and any
arrow cones `Q₁` over `e₁` and `Q₂` over `e₂`, the induced maps `apex(q_y) ⟶ apex(q_z)` coincide
in `hX`. -/
theorem sphereCotensorApexEdge_eq_of_homMk_eq (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {y z : X _⦋0⦌} {e₁ e₂ : Edge y z} (he : homMk e₁ = homMk e₂)
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = SSet.const y) (hlimy : IsLimitDiagram qy)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
    (hqz : simplicialJoinInr _ _ ≫ qz = SSet.const z) (hlimz : IsLimitDiagram qz)
    {Q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e₁))
    (hlim₁ : IsLimitDiagram Q₁)
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e₂))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1)) :
    (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀).hom ≫
      homMk (sphereCotensorApexEdge Q₁) ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁ hqz hlimz).hom =
    (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
      homMk (sphereCotensorApexEdge Q₂) ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁ hqz hlimz).hom := by
  -- Construct a `2`-simplex witnessing `Edge.id y ≫ e₁ = e₂`.
  have hcomp : homMk (Edge.id y) ≫ homMk e₁ = homMk e₂ := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, he]
  obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm c.simplex
  let vσ : ((ihom (Δ[2] : SSet.{u + 1})).obj X) _⦋0⦌ := SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X σ
  have : (∂Δ[n + 1] : SSet.{u + 1}).Finite := inferInstance
  obtain ⟨R₀, hRbase₀, _, hRpt₀⟩ :=
    exists_pointwiseLimitDiagram (K := (∂Δ[n + 1] : SSet.{u + 1})) (A := (Δ[2] : SSet.{u + 1}))
      (C := X) (SSet.const vσ) (fun a ↦ by
        obtain ⟨c', hc', hclim'⟩ := hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[n + 1] : SSet.{u + 1})
          (SSet.const vσ ≫ evalAtVertex a X)
        exact ⟨c', hc', hclim'⟩)
  let R : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X := R₀
  have hRbase : simplicialJoinInr _ _ ≫ R = SSet.const vσ := hRbase₀
  have hRpt : ∀ a : (Δ[2] : SSet.{u + 1}) _⦋0⦌, IsLimitDiagram (R ≫ evalAtVertex a X) := hRpt₀
  let faceMap (j : Fin 3) : (ihom (Δ[2] : SSet.{u + 1})).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (MonoidalClosed.pre (stdSimplex.δ j)).app X
  let apexR : ((ihom (Δ[2] : SSet.{u + 1})).obj X) _⦋0⦌ :=
    SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫ R)
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ X := (SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X).symm apexR
  let Rface (j : Fin 3) : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X := R ≫ faceMap j
  have hRface_base (j : Fin 3) {a b : X _⦋0⦌} (ej : Edge a b) (hj : stdSimplex.δ j ≫ σ = SSet.yonedaEquiv.symm ej.edge) :
      simplicialJoinInr _ _ ≫ Rface j = SSet.const (arrowVertexOfEdge ej) := by
    dsimp only [Rface, faceMap]
    rw [← Category.assoc, hRbase, SSet.const_comp, SSet.functionSpaceVertexEquiv_pre, hj,
      functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
  have hRface_lim (j : Fin 3) : IsLimitDiagram (Rface j) ∧
      IsLimitDiagram (Rface j ≫ arrowEndpoint X 0) ∧ IsLimitDiagram (Rface j ≫ arrowEndpoint X 1) := by
    have h0 : IsLimitDiagram (Rface j ≫ arrowEndpoint X 0) := by
      dsimp only [Rface, faceMap]; rw [Category.assoc, pre_delta_comp_arrowEndpoint j 0]; exact hRpt _
    have h1 : IsLimitDiagram (Rface j ≫ arrowEndpoint X 1) := by
      dsimp only [Rface, faceMap]; rw [Category.assoc, pre_delta_comp_arrowEndpoint j 1]; exact hRpt _
    refine ⟨isLimitDiagram_functor_of_pointwise (Rface j) fun a ↦ ?_, h0, h1⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact h0
    · exact h1
  have hR2_base : simplicialJoinInr _ _ ≫ Rface 2 = SSet.const (arrowVertexOfEdge (Edge.id y)) :=
    hRface_base 2 (Edge.id y) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂])
  have hR0_base : simplicialJoinInr _ _ ≫ Rface 0 = SSet.const (arrowVertexOfEdge e₁) :=
    hRface_base 0 e₁ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀])
  have hR1_base : simplicialJoinInr _ _ ≫ Rface 1 = SSet.const (arrowVertexOfEdge e₂) :=
    hRface_base 1 e₂ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁])
  have hτ_edge (j : Fin 3) : (sphereCotensorApexEdge (Rface j)).edge = X.δ j (SSet.yonedaEquiv τ) := by
    change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ R ≫ faceMap j))).edge = _
    have h1 : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ R ≫ faceMap j) =
        (faceMap j).app (op ⦋0⦌) apexR := by rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [h1, show apexR = SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X τ from
      (Equiv.apply_symm_apply _ _).symm, SSet.functionSpaceVertexEquiv_pre, arrowVertexEdge_edge_eq,
      arrowVertexEquiv_functionSpaceVertexEquiv, stdSimplex.yonedaEquiv_δ_comp]
  have hR2_simpl := sphereCotensorApexEdge_id_eq hqy hlimy hR2_base (hRface_lim 2).1
    (hRface_lim 2).2.1 (hRface_lim 2).2.2
  have hL := limitConeApexIso_sphereCotensor_eq hqy hlimy hqz hlimz hR0_base (hRface_lim 0).1
    (hRface_lim 0).2.1 (hRface_lim 0).2.2 hQ₁ hlim₁ hlim₁₀ hlim₁₁
  have hR := limitConeApexIso_sphereCotensor_eq hqy hlimy hqz hlimz hR1_base (hRface_lim 1).1
    (hRface_lim 1).2.1 (hRface_lim 1).2.2 hQ₂ hlim₂ hlim₂₀ hlim₂₁
  have hEq01 : Rface 2 ≫ arrowEndpoint X 1 = Rface 0 ≫ arrowEndpoint X 0 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, pre_delta_comp_arrowEndpoint 2 1, pre_delta_comp_arrowEndpoint 0 0]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v X) (stdSimplex.obj₀Equiv.injective rfl)
  have hEq21 : Rface 2 ≫ arrowEndpoint X 0 = Rface 1 ≫ arrowEndpoint X 0 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, pre_delta_comp_arrowEndpoint 2 0, pre_delta_comp_arrowEndpoint 1 0]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v X) (stdSimplex.obj₀Equiv.injective rfl)
  have hEq02 : Rface 0 ≫ arrowEndpoint X 1 = Rface 1 ≫ arrowEndpoint X 1 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, pre_delta_comp_arrowEndpoint 0 1, pre_delta_comp_arrowEndpoint 1 1]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v X) (stdSimplex.obj₀Equiv.injective rfl)
  have hTri := homMk_triangle_of_simplex (SSet.yonedaEquiv τ)
    (sphereCotensorApexEdge (Rface 2)) (sphereCotensorApexEdge (Rface 0))
    (sphereCotensorApexEdge (Rface 1)) (hτ_edge 2) (hτ_edge 0) (hτ_edge 1)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq01)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq21)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq02.symm)
  have hIsoEq {a : X _⦋0⦌} {q q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
      (heq : q = q') (hq : simplicialJoinInr _ _ ≫ q = SSet.const a) (hl : IsLimitDiagram q)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const a) (hl' : IsLimitDiagram q') :
      (limitConeApexIso hq hl hq' hl').hom =
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) heq) := by
    subst heq; rw [limitConeApexIso_refl, eqToHom_refl]
  rw [hL, hR]
  have h01 : (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_one hR2_base) (hRface_lim 2).2.2).hom ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq01) =
      (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hR0_base) (hRface_lim 0).2.1).hom := by
    rw [← hIsoEq hEq01 (sphereCotensorArrowCone_base_one hR2_base) (hRface_lim 2).2.2
      (sphereCotensorArrowCone_base_zero hR0_base) (hRface_lim 0).2.1, limitConeApexIso_trans]
  have h21 : (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hR2_base) (hRface_lim 2).2.1).hom ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq21) =
      (limitConeApexIso hqy hlimy (sphereCotensorArrowCone_base_zero hR1_base) (hRface_lim 1).2.1).hom := by
    rw [← hIsoEq hEq21 (sphereCotensorArrowCone_base_zero hR2_base) (hRface_lim 2).2.1
      (sphereCotensorArrowCone_base_zero hR1_base) (hRface_lim 1).2.1, limitConeApexIso_trans]
  have h02 : eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq02.symm) ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom =
      (limitConeApexIso (sphereCotensorArrowCone_base_one hR1_base) (hRface_lim 1).2.2 hqz hlimz).hom := by
    rw [← hIsoEq hEq02.symm (sphereCotensorArrowCone_base_one hR1_base) (hRface_lim 1).2.2
      (sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2, limitConeApexIso_trans]
  have hTri' : homMk (sphereCotensorApexEdge (Rface 2)) ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq01) ≫
      homMk (sphereCotensorApexEdge (Rface 0)) ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom =
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq21) ≫
      homMk (sphereCotensorApexEdge (Rface 1)) ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq02.symm) ≫
      (limitConeApexIso (sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom := by
    have hEq := congrArg (· ≫ (limitConeApexIso (sphereCotensorArrowCone_base_one hR0_base)
      (hRface_lim 0).2.2 hqz hlimz).hom) hTri
    simpa only [Category.assoc] using hEq
  rw [← h01, ← hR2_simpl, Category.assoc, Category.assoc, hTri', h02, ← Category.assoc, h21]

end SphereHomotopyGroupFunctoriality

/-! ## Section 3: HTT Proposition 7.2.2.12 + `fiberIso` Compatibility Data and Gerbe Bandings -/

section PureProp72212AndBanding

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- **Sphere homotopy group presentation of an object `y` of an `∞`-topos `X` in degree `m + 1`.**
Packages a sphere-cotensor limit cone `q : Δ[0] ⋆ ∂Δ[m + 2] ⟶ X` on `const y`, a `0`-truncation
`τ : cotensorEvaluation q (boundaryLastVertex (m + 1)) ⟶ t` in `X_{/y}`, and the unique
group object structure `grpObj` on `t` in `h(X_{/y})` for which `τ` is a homomorphism
(HTT Definition 6.5.1.1 and `HigherToposTheory.Chapter7.SphereHomotopyGroupObjects`). -/
structure SphereHomotopyGroupData (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) (y : X _⦋0⦌) where
  /-- A limit cone for the sphere cotensor `y^{S^{m+1}}`. -/
  q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X
  /-- `q` is a cone on the constant diagram at `y`. -/
  hq : simplicialJoinInr _ _ ≫ q = SSet.const y
  /-- `q` is a limit cone. -/
  hlim : IsLimitDiagram q
  /-- The homotopy group object `π_{m+1}(y)` in `X_{/y}`. -/
  t : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌
  /-- The `0`-truncation `y^{S^{m+1}} ⟶ π_{m+1}(y)` in `X_{/y}`. -/
  τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t
  /-- `τ` is a `0`-truncation in `X_{/y}`. -/
  hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)
  /-- Chosen finite products on `h(X_{/y})`. -/
  cartSlice : CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory
  /-- The canonical group object structure on `π_{m+1}(y)` in `h(X_{/y})`. -/
  grpObj : letI := cartSlice; GrpObj (HomotopyCategory.mk t)
  /-- `τ` is a homomorphism from `sphereEvaluationGrpObj` to `grpObj`. -/
  isMonHom_τ : letI := cartSlice; letI := sphereEvaluationGrpObj hq hlim; letI := grpObj;
    IsMonHom (homMk τ)

/-- Every object `y` of an `∞`-topos `X` unconditionally admits a `SphereHomotopyGroupData` in
every positive degree `m + 1`. -/
theorem nonempty_sphereHomotopyGroupData (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) (y : X _⦋0⦌) :
    Nonempty (SphereHomotopyGroupData hX m y) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let hS := isInfinityTopos_simplicialOvercategory hX y
  have : HasFiniteProducts (simplicialOvercategory (SSet.const y :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    hS.hasFiniteProducts_homotopyCategory
  let cartSlice : CartesianMonoidalCategory (simplicialOvercategory (SSet.const y :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let := cartSlice
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroup y (m + 1) (boundaryLastVertex (m + 1))
  have : (∂Δ[m + 1 + 1] : SSet.{u + 1}).Finite := inferInstance
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[m + 1 + 1] : SSet.{u + 1})
    (SSet.const y)
  obtain ⟨G, τ, hτ, hG, -⟩ := hb.exists_grpObj hX hq hlim
  exact ⟨⟨q, hq, hlim, t, τ, hτ, cartSlice, G, hG⟩⟩

/-- The target object `piData.t` of `SphereHomotopyGroupData` is `0`-truncated in `X_{/y}`. -/
theorem SphereHomotopyGroupData.isTruncatedObject {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {y : X _⦋0⦌} (piData : SphereHomotopyGroupData hX m y) :
    IsTruncatedObject 0 piData.t := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact ((isLocalizationMorphism_zero_iff_bijective piData.τ).1 piData.hτ).1

/-- Transport `piData.τ` to any other limit cone `q'` on `const y` along `cotensorComparisonIso`. -/
def SphereHomotopyGroupData.transportedTruncation {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {y : X _⦋0⦌} (piData : SphereHomotopyGroupData hX m y)
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y) (hlim' : IsLimitDiagram q') :
    Edge (cotensorEvaluation q' hq' (boundaryLastVertex (m + 1))) piData.t := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (exists_edge_of_homotopyCategory_hom
    ((cotensorComparisonIso hq' hlim' piData.hq piData.hlim (boundaryLastVertex (m + 1))).hom ≫
      homMk piData.τ)).choose

theorem SphereHomotopyGroupData.homMk_transportedTruncation {hX : IsInfinityTopos.{u, u + 1} X}
    {m : ℕ} {y : X _⦋0⦌} (piData : SphereHomotopyGroupData hX m y)
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y) (hlim' : IsLimitDiagram q') :
    homMk (piData.transportedTruncation hq' hlim') =
      (cotensorComparisonIso hq' hlim' piData.hq piData.hlim (boundaryLastVertex (m + 1))).hom ≫
        homMk piData.τ := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (exists_edge_of_homotopyCategory_hom
    ((cotensorComparisonIso hq' hlim' piData.hq piData.hlim (boundaryLastVertex (m + 1))).hom ≫
      homMk piData.τ)).choose_spec

theorem SphereHomotopyGroupData.isLocalizationMorphism_transportedTruncation
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ} {y : X _⦋0⦌}
    (piData : SphereHomotopyGroupData hX m y)
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y) (hlim' : IsLimitDiagram q') :
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (piData.transportedTruncation hq' hlim').edge) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [isLocalizationMorphism_zero_iff_bijective]
  refine ⟨piData.isTruncatedObject, fun z hz ↦ ?_⟩
  have h1 := ((isLocalizationMorphism_zero_iff_bijective piData.τ).1 piData.hτ).2 z hz
  let iso := cotensorComparisonIso hq' hlim' piData.hq piData.hlim (boundaryLastVertex (m + 1))
  have heq : (fun s : HomotopyCategory.mk piData.t ⟶ HomotopyCategory.mk z ↦
      homMk (piData.transportedTruncation hq' hlim') ≫ s) =
      iso.symm.homFromEquiv ∘ (fun s ↦ homMk piData.τ ≫ s) := by
    funext s
    rw [piData.homMk_transportedTruncation hq' hlim']
    simp [Iso.homFromEquiv, iso]
  rw [heq]
  exact iso.symm.homFromEquiv.bijective.comp h1

/-- Canonical induced map `π_{m+1}(e) : piY.t ⟶ P.functor piZ.t` in `h(X_{/y})` for fixed
homotopy group presentations `piY, piZ` and any arrow cone `Q` over `e : Edge y z`. -/
def canonicalSphereHomotopyGroupMap (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ}
    {y z : X _⦋0⦌} (piY : SphereHomotopyGroupData hX m y) (piZ : SphereHomotopyGroupData hX m z)
    {e : Edge y z} (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
    HomotopyCategory.mk piY.t ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) piZ.t) :=
  sphereHomotopyGroupMap hX P hQ (boundaryLastVertex (m + 1))
    (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)
    (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ) hlim₁)
    (piY.isLocalizationMorphism_transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)
    piZ.isTruncatedObject

/-- Canonical total map `π_{m+1}(e)_total : src(piY.t) ⟶ src(piZ.t)` in `hX`. -/
def canonicalSphereHomotopyGroupTotalMap (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ}
    {y z : X _⦋0⦌} (piY : SphereHomotopyGroupData hX m y) (piZ : SphereHomotopyGroupData hX m z)
    {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
    HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) piY.t) ⟶
      HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) piZ.t) :=
  sphereHomotopyGroupTotalMap hX hQ (boundaryLastVertex (m + 1))
    (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)
    (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ) hlim₁)
    (piY.isLocalizationMorphism_transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)
    piZ.isTruncatedObject

theorem canonicalSphereHomotopyGroupMap_comp_edge (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ}
    {y z : X _⦋0⦌} (piY : SphereHomotopyGroupData hX m y) (piZ : SphereHomotopyGroupData hX m z)
    {e : Edge y z} (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        (canonicalSphereHomotopyGroupMap hX piY piZ P hQ hlim₀ hlim₁) ≫
      homMk (P.edge piZ.t) =
    canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ :=
  sphereHomotopyGroupMap_comp_edge_eq_total hX P hQ (boundaryLastVertex (m + 1)) _ _ _ _

/-- **Homotopy invariance of `canonicalSphereHomotopyGroupTotalMap` into any discrete object `A`.**
If `e₁, e₂ : Edge y z` represent the same homotopy class `homMk e₁ = homMk e₂`, then for any
pointwise sphere-cotensor arrow cones `Q₁` over `e₁` and `Q₂` over `e₂`, any `0`-truncated object
`A` of `X`, and any morphism `ρ : src(piZ.t) ⟶ A` in `hX`, the composites
`canonicalSphereHomotopyGroupTotalMap e₁ Q₁ ≫ ρ` and
`canonicalSphereHomotopyGroupTotalMap e₂ Q₂ ≫ ρ` coincide in `hX`. -/
theorem canonicalSphereHomotopyGroupTotalMap_comp_discrete_eq_of_homMk_eq
    (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ} {y z A : X _⦋0⦌}
    (hA : IsTruncatedObject 0 A)
    (piY : SphereHomotopyGroupData hX m y) (piZ : SphereHomotopyGroupData hX m z)
    {e₁ e₂ : Edge y z} (he : homMk e₁ = homMk e₂)
    {Q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e₁))
    (hlim₁ : IsLimitDiagram Q₁)
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e₂))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1))
    (ρ : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) piZ.t) ⟶
      HomotopyCategory.mk A) :
    canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ₁ hlim₁₀ hlim₁₁ ≫ ρ =
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ₂ hlim₂₀ hlim₂₁ ≫ ρ := by
  -- Precomposition with the `1`-connective map `piY.τ.map π_y` is bijective on maps into `A`.
  have h1conn : IsNConnective (connectivityDegreeOfInt (0 + 1))
      (piY.τ.map (simplicialOvercategoryProjection (SSet.const y))) :=
    hX.isNConnective_map_of_isLocalizationMorphism_zero piY.τ piY.hτ
  have hbij := bijective_homMk_comp_of_isIso_nativePrecomposition
    (piY.τ.map (simplicialOvercategoryProjection (SSet.const y)))
    (hX.connectivityAmbient.isIso_nativePrecomposition _ h1conn hA)
  apply hbij.1
  dsimp only
  have hEval (e : Edge y z)
      (Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
      (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
      (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
      have hy : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
          (cotensorEvaluation piY.q piY.hq (boundaryLastVertex (m + 1))) =
          SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ piY.q) := by
        rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
          simplicialOvercategoryProjection_overcategoryVertex]
      have hz : (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌)
          (cotensorEvaluation piZ.q piZ.hq (boundaryLastVertex (m + 1))) =
          SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ piZ.q) := by
        rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
          simplicialOvercategoryProjection_overcategoryVertex]
      homMk (piY.τ.map (simplicialOvercategoryProjection (SSet.const y))) ≫
        canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ =
      eqToHom (congrArg HomotopyCategory.mk hy) ≫
        (limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ) hlim₀).hom ≫
        homMk (sphereCotensorApexEdge Q) ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ) hlim₁ piZ.hq piZ.hlim).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hz.symm) ≫
        homMk (piZ.τ.map (simplicialOvercategoryProjection (SSet.const z))) := by
    intro hy hz
    have hτ := sphereHomotopyGroupTotalMap_comp_τ hX hQ (boundaryLastVertex (m + 1))
      (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)
      (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ) hlim₁)
      (piY.isLocalizationMorphism_transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)
      piZ.isTruncatedObject
    have hτy_proj : homMk ((piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀).map
        (simplicialOvercategoryProjection (SSet.const y))) =
        homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
          (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ) hlim₀
            piY.hq piY.hlim (boundaryLastVertex (m + 1))).hom ≫
          homMk (piY.τ.map (simplicialOvercategoryProjection (SSet.const y))) := by
      change homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
          (homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)) = _
      rw [piY.homMk_transportedTruncation, homotopyCategoryMap_comp]
      rfl
    have hτz_proj : homMk ((piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ) hlim₁).map
        (simplicialOvercategoryProjection (SSet.const z))) =
        homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const z))
          (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ) hlim₁
            piZ.hq piZ.hlim (boundaryLastVertex (m + 1))).hom ≫
          homMk (piZ.τ.map (simplicialOvercategoryProjection (SSet.const z))) := by
      change homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const z))
          (homMk (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ) hlim₁)) = _
      rw [piZ.homMk_transportedTruncation, homotopyCategoryMap_comp]
      rfl
    have hIsoY := cotensorComparisonIso_projection (sphereCotensorArrowCone_base_zero hQ) hlim₀
      piY.hq piY.hlim (boundaryLastVertex (m + 1))
    have hIsoZ := cotensorComparisonIso_projection (sphereCotensorArrowCone_base_one hQ) hlim₁
      piZ.hq piZ.hlim (boundaryLastVertex (m + 1))
    have hInvY : (limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ) hlim₀).hom ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_zero hQ) hlim₀ piY.hq piY.hlim).hom = 𝟙 _ := by
      rw [limitConeApexIso_trans, limitConeApexIso_refl]
    have hy' : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ)
          (boundaryLastVertex (m + 1))) =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q ≫ arrowEndpoint X 0) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    have hz' : (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌)
        (cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ)
          (boundaryLastVertex (m + 1))) =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q ≫ arrowEndpoint X 1) := by
      rw [cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    rw [hτy_proj, hτz_proj] at hτ
    have hP := congrArg (fun m ↦ eqToHom (congrArg HomotopyCategory.mk hy) ≫
      (limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ) hlim₀).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hy'.symm) ≫ m) hτ
    have hLHS_id :
        eqToHom (congrArg HomotopyCategory.mk hy) ≫
        (limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ) hlim₀).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hy'.symm) ≫
        homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
          (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ) hlim₀
            piY.hq piY.hlim (boundaryLastVertex (m + 1))).hom = 𝟙 _ := by
      have h1 : eqToHom (congrArg HomotopyCategory.mk hy'.symm) ≫
          homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
            (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ) hlim₀
              piY.hq piY.hlim (boundaryLastVertex (m + 1))).hom =
          (limitConeApexIso (sphereCotensorArrowCone_base_zero hQ) hlim₀ piY.hq piY.hlim).hom ≫
            eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
        rw [← hIsoY]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [h1, ← Category.assoc (limitConeApexIso _ _ _ _).hom, hInvY, Category.id_comp,
        eqToHom_trans, eqToHom_refl]
    have hRHS_z :
        eqToHom (congrArg HomotopyCategory.mk hz'.symm) ≫
          homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const z))
            (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ) hlim₁
              piZ.hq piZ.hlim (boundaryLastVertex (m + 1))).hom =
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ) hlim₁ piZ.hq piZ.hlim).hom ≫
          eqToHom (congrArg HomotopyCategory.mk hz.symm) := by
      rw [← hIsoZ]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hLHS_rew :
        eqToHom (congrArg HomotopyCategory.mk hy) ≫
        (limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ) hlim₀).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hy'.symm) ≫
        (homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
          (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ) hlim₀
            piY.hq piY.hlim (boundaryLastVertex (m + 1))).hom ≫
          homMk (piY.τ.map (simplicialOvercategoryProjection (SSet.const y)))) ≫
        canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ =
        homMk (piY.τ.map (simplicialOvercategoryProjection (SSet.const y))) ≫
          canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ := by
      calc
        _ = (eqToHom (congrArg HomotopyCategory.mk hy) ≫
            (limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ) hlim₀).hom ≫
            eqToHom (congrArg HomotopyCategory.mk hy'.symm) ≫
            homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
              (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ) hlim₀
                piY.hq piY.hlim (boundaryLastVertex (m + 1))).hom) ≫
            homMk (piY.τ.map (simplicialOvercategoryProjection (SSet.const y))) ≫
            canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ := by
              simp only [Category.assoc]
        _ = _ := by rw [hLHS_id, Category.id_comp]
    change eqToHom (congrArg HomotopyCategory.mk hy) ≫
      (limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ) hlim₀).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hy'.symm) ≫
      (homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const y))
          (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ) hlim₀
            piY.hq piY.hlim (boundaryLastVertex (m + 1))).hom ≫
        homMk (piY.τ.map (simplicialOvercategoryProjection (SSet.const y)))) ≫
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ = _ at hP
    rw [← hLHS_rew, hP]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (eqToHom (congrArg HomotopyCategory.mk hz'.symm)), hRHS_z, Category.assoc]
  rw [← Category.assoc (homMk (piY.τ.map (simplicialOvercategoryProjection (SSet.const y)))),
    hEval e₁ Q₁ hQ₁ hlim₁₀ hlim₁₁,
    ← Category.assoc (homMk (piY.τ.map (simplicialOvercategoryProjection (SSet.const y)))),
    hEval e₂ Q₂ hQ₂ hlim₂₀ hlim₂₁]
  have hApex := sphereCotensorApexEdge_eq_of_homMk_eq hX he piY.hq piY.hlim piZ.hq piZ.hlim
    hQ₁ hlim₁ hlim₁₀ hlim₁₁ hQ₂ hlim₂ hlim₂₀ hlim₂₁
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc _ (homMk (sphereCotensorApexEdge Q₁)),
    ← Category.assoc _ (homMk (sphereCotensorApexEdge Q₂))]
  have hApex' :
      ((limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀).hom ≫
        homMk (sphereCotensorApexEdge Q₁)) ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁ piZ.hq piZ.hlim).hom =
      ((limitConeApexIso piY.hq piY.hlim (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
        homMk (sphereCotensorApexEdge Q₂)) ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁ piZ.hq piZ.hlim).hom := by
    simpa only [Category.assoc] using hApex
  rw [← Category.assoc _ (limitConeApexIso _ _ piZ.hq piZ.hlim).hom,
    ← Category.assoc _ (limitConeApexIso _ _ piZ.hq piZ.hlim).hom, hApex']

/-- **Banding of an `(m + 1)`-gerbe `y` by a discrete group object `A` (HTT Lemma 7.2.2.24).**
Packages a sphere homotopy group presentation `piData` of `y` in degree `m + 1` together with a
fixed group-object isomorphism `iso : π_{m+1}(y) ≅ y × A` in `h(X_{/y})` (with `y × A` carrying
the constant group object structure `constantSliceGrpObj`). -/
structure GerbeBanding (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    (m : ℕ) (y : X _⦋0⦌) (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy) where
  /-- Sphere homotopy group presentation of `y` in degree `m + 1`. -/
  piData : SphereHomotopyGroupData hX m y
  /-- Fixed banding isomorphism `φ : π_{m+1}(y) ≅ y × A` in `h(X_{/y})`. -/
  iso : HomotopyCategory.mk piData.t ≅ HomotopyCategory.mk (overcategoryVertex πy₁)
  /-- `iso` is a homomorphism of group objects in `h(X_{/y})`. -/
  isMonHom : letI := piData.cartSlice; letI := piData.grpObj;
    letI := constantSliceGrpObj hqy hlimy hy₁ hy₂;
    IsMonHom iso.hom

/-- Transport a `GerbeBanding` along an equality of base vertices `y₁ = y₂`. -/
def GerbeBanding.castBase {hX : IsInfinityTopos.{u, u + 1} X}
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {y₁ y₂ : X _⦋0⦌} (hy : y₁ = y₂)
    {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    {hqy₁ : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y₁) (SSet.const A.val)}
    (hqy₂ : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y₂) (SSet.const A.val))
    {hlimy : IsLimitDiagram qy}
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y₁}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    {hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy}
    {hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy}
    (band : GerbeBanding hX m y₁ A hqy₁ hlimy hy₁ hy₂) :
    GerbeBanding hX m y₂ A hqy₂ hlimy (πy₁ := πy₁.ofEq rfl hy) (by exact hy₁) hy₂ := by
  subst hy
  exact band

/-- Transfer a `GrpObj` structure along an isomorphism `e : M ≅ Y` in a Cartesian monoidal
category. -/
@[instance_reducible]
def grpObjOfIso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {M Y : C} [GrpObj M] (e : M ≅ Y) : GrpObj Y :=
  letI : MonObj Y := MonObj.ofIso e
  { inv := e.inv ≫ GrpObj.inv ≫ e.hom
    left_inv := by
      change lift (e.inv ≫ GrpObj.inv ≫ e.hom) (𝟙 Y) ≫ (e.inv ⊗ₘ e.inv) ≫ μ[M] ≫ e.hom =
        toUnit Y ≫ η[M] ≫ e.hom
      rw [lift_map_assoc, Category.id_comp, Category.assoc e.inv, Category.assoc GrpObj.inv,
        e.hom_inv_id, Category.comp_id]
      have h1 : lift (e.inv ≫ GrpObj.inv) e.inv = e.inv ≫ lift GrpObj.inv (𝟙 M) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h1, Category.assoc, GrpObj.left_inv_assoc, ← Category.assoc e.inv (toUnit M),
        toUnit_unique (e.inv ≫ toUnit M) (toUnit Y)]
    right_inv := by
      change lift (𝟙 Y) (e.inv ≫ GrpObj.inv ≫ e.hom) ≫ (e.inv ⊗ₘ e.inv) ≫ μ[M] ≫ e.hom =
        toUnit Y ≫ η[M] ≫ e.hom
      rw [lift_map_assoc, Category.id_comp, Category.assoc e.inv, Category.assoc GrpObj.inv,
        e.hom_inv_id, Category.comp_id]
      have h1 : lift e.inv (e.inv ≫ GrpObj.inv) = e.inv ≫ lift (𝟙 M) GrpObj.inv := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h1, Category.assoc, GrpObj.right_inv_assoc, ← Category.assoc e.inv (toUnit M),
        toUnit_unique (e.inv ≫ toUnit M) (toUnit Y)] }

theorem isMonHom_grpObjOfIso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {M Y : C} [GrpObj M] (e : M ≅ Y) :
    letI := grpObjOfIso e; IsMonHom e.hom := by
  let := grpObjOfIso e
  refine ⟨rfl, ?_⟩
  change μ[M] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ (e.inv ⊗ₘ e.inv) ≫ μ[M] ≫ e.hom
  rw [← Category.assoc (e.hom ⊗ₘ e.hom), tensorHom_comp_tensorHom, e.hom_inv_id,
    tensorHom_id, id_whiskerRight, Category.id_comp]

/-- The group object structure on `A` in `hX` transferred from a discrete group object
`G : Grp(Disc(X))` along an isomorphism `e : G.X ≅ A` in `Disc(X)`. -/
@[instance_reducible]
def grpObjOfDiscreteIso (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : Grp (discreteObjectsCategory X)) (e : G.X ≅ HomotopyCategory.mk A) :
    GrpObj (HomotopyCategory.mk A.val) :=
  letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX
  letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI : GrpObj ((discreteObjectsInclusion X).obj G.X) :=
    (discreteObjectsInclusion X).grpObjObj
  grpObjOfIso ((discreteObjectsInclusion X).mapIso e)

theorem grpObjOfDiscreteIso_eq_of_hom_eq (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : Grp (discreteObjectsCategory X)) {e₁ e₂ : G.X ≅ HomotopyCategory.mk A}
    (he : e₁.hom = e₂.hom) :
    grpObjOfDiscreteIso hX A G e₁ = grpObjOfDiscreteIso hX A G e₂ := by
  have heq : e₁ = e₂ := Iso.ext he
  subst heq
  rfl

/-- **HTT Proposition 7.2.2.12 plus `fiberIso` compatibility data (no banding-compatibility fields).**
Packages the Eilenberg–MacLane equivalence of HTT Proposition 7.2.2.12(2)–(3) for an `∞`-topos `X`
and degree `m + 1 ≥ 1` **together with** its `fiberIso` / `fiberIso_isMonHom` /
`fiberIso_naturality` compatibility data against this module's sphere-homotopy maps:
1. A categorical equivalence `F : EM_{m+1}(X) ⟶ N(𝒢)` into the nerve of an ordinary category `𝒢`
   equipped with a fully faithful forgetful functor `toGrp : 𝒢 ⥤ Grp(Disc(X))` lifting
   `U : 𝒢 ⥤ Disc(X)` (`Grp(Disc(X))` for `m = 0`, `CommGrp(Disc(X))` for `m ≥ 1`).
2. Compatibility of `F` with the sphere homotopy group maps of this module (HTT Definition 6.5.1.1):
   - at every vertex `p : 1_X ⟶ y` of `EM_{m+1}(X)`, a group-object isomorphism
     `fiberIso : F(p) ≅ p^*(π_{m+1}(y))` in `hX` (`fiberIso_isMonHom`);
   - on every morphism `α : p ⟶ q` in `h(EM_{m+1}(X))` covering `e : y ⟶ z`, naturality of
     `fiberIso` with respect to `canonicalSphereHomotopyGroupTotalMap` (`fiberIso_naturality`).

Connecting a standalone formalization of HTT Proposition 7.2.2.12 still requires an adapter
supplying `fiberIso`, `fiberIso_isMonHom`, and `fiberIso_naturality`. -/
structure PureProp72212Input (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U) where
  /-- The homotopy-group equivalence `π_{m+1} : EM_{m+1}(X) ⟶ N(𝒢)` of HTT Proposition 7.2.2.12. -/
  F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢
  /-- `F` is a categorical equivalence. -/
  isEquiv : SimplicialMap.IsCategoricalEquivalence F
  /-- Identification of `F(p)` with `p^*(π_{m+1}(y))` in `hX` for every `p : 1_X ⟶ y` in
  `EM_{m+1}(X)`, every sphere homotopy group presentation `piY` of `y`, and every slice pullback
  `P` along `p`. -/
  fiberIso : ∀ (p : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
    (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge)),
    (discreteObjectsInclusion X).obj
      (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
        ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk p)))) ≅
      (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk piY.t)
  /-- `fiberIso` respects the group-object structure: the group structure of `F(p)` in
  `Grp(Disc(X))` is the pullback along `p` of the sphere homotopy group structure of `π_{m+1}(y)`. -/
  fiberIso_isMonHom : ∀ (p : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
    (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge)),
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI := piY.cartSlice
    letI := piY.grpObj
    letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
      preservesFiniteProducts_slicePullbackFibreFunctor hX
        (pointedObjects_source_isFinal ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p.property⟩) P
    letI : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI : MonObj ((slicePullbackFibreFunctor P).obj (HomotopyCategory.mk piY.t)) :=
      (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk piY.t)
    let Gp : Grp (discreteObjectsCategory X) :=
      toGrp.obj ((nerveHomotopyEquiv 𝒢).functor.obj
        ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk p)))
    letI : MonObj ((discreteObjectsInclusion X).obj Gp.X) :=
      (discreteObjectsInclusion X).monObjObj Gp.X
    IsMonHom (eqToHom (congrArg (discreteObjectsInclusion X).obj
        (show Gp.X = U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk p))) from
          Functor.congr_obj htogrp ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk p))))) ≫
      (fiberIso p piY P).hom)
  /-- Naturality of `fiberIso` on morphisms `α : p ⟶ q` of `h(EM_{m+1}(X))` covering `e : y ⟶ z`. -/
  fiberIso_naturality : ∀ {p q : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌}
    (α : HomotopyCategory.mk p ⟶ HomotopyCategory.mk q)
    (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
    (piZ : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) q.val))
    (Pp : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge))
    (Pq : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) q.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) q.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge q.val).edge))
    {e : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) ((arrowEndpoint X 1).app (op ⦋0⦌) q.val)}
    (_he : homMk e = (SSet.mapHomotopyCategory
      ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)).map α)
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)),
    (fiberIso p piY Pp).hom ≫
      homMk (Pp.edge piY.t) ≫
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ =
    (discreteObjectsInclusion X).map
        (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map α))) ≫
      (fiberIso q piZ Pq).hom ≫
      homMk (Pq.edge piZ.t)

/-- HTT Proposition 7.2.2.12(2) + `fiberIso` compatibility input for `n = 1` and
`𝒢 = Grp(Disc(X))`. -/
abbrev PureProp72212GrpInput (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] :=
  PureProp72212Input hX 0 (Grp (discreteObjectsCategory X)) (Grp.forget (discreteObjectsCategory X))
    (𝟭 (Grp (discreteObjectsCategory X))) rfl

/-- HTT Proposition 7.2.2.12(3) + `fiberIso` compatibility input for `n = m + 2 ≥ 2` and
`𝒢 = CommGrp(Disc(X))`. -/
abbrev PureProp72212CommGrpInput (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)] (m : ℕ) :=
  PureProp72212Input hX (m + 1) (CommGrp (discreteObjectsCategory X))
    (CommGrp.forget (discreteObjectsCategory X))
    (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl

end PureProp72212AndBanding

/-! ## Section 4: Unconditional discharge of `BandedGerbeEMInput` and HTT Lemma 7.2.2.24 -/

section BandedGerbeAdapter

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- Lifting a monoid-object isomorphism in `hX` between images of `Grp(Disc(X))` objects back to
an isomorphism in `Grp(Disc(X))`, using full faithfulness and finite-product preservation of
`discreteObjectsInclusion X`. -/
private def liftGrpIsoFromHomotopyCategory (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (G H : Grp (discreteObjectsCategory X))
    (e : (discreteObjectsInclusion X).obj G.X ≅ (discreteObjectsInclusion X).obj H.X)
    (he : letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
            preservesFiniteProducts_discreteObjectsInclusion hX
          letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
          letI := (discreteObjectsInclusion X).monObjObj G.X
          letI := (discreteObjectsInclusion X).monObjObj H.X
          IsMonHom e.hom) :
    G ≅ H := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let I := discreteObjectsInclusion X
  let ff := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary.some
  have : I.Faithful := ff.faithful
  let eDisc : G.X ≅ H.X := ff.preimageIso e
  have hMap : I.map eDisc.hom = e.hom := ff.map_preimage e.hom
  have hOne : η[G.X] ≫ eDisc.hom = η[H.X] := by
    apply I.map_injective
    have h1 := @IsMonHom.one_hom _ _ _ (I.obj G.X) (I.obj H.X) (I.monObjObj G.X) (I.monObjObj H.X)
      e.hom he
    change (Functor.LaxMonoidal.ε I ≫ I.map η[G.X]) ≫ e.hom = Functor.LaxMonoidal.ε I ≫ I.map η[H.X] at h1
    rw [Functor.map_comp, hMap]
    exact (cancel_epi (Functor.LaxMonoidal.ε I)).1 (by rwa [← Category.assoc])
  have hMul : μ[G.X] ≫ eDisc.hom = (eDisc.hom ⊗ₘ eDisc.hom) ≫ μ[H.X] := by
    apply I.map_injective
    have h1 := @IsMonHom.mul_hom _ _ _ (I.obj G.X) (I.obj H.X) (I.monObjObj G.X) (I.monObjObj H.X)
      e.hom he
    change (Functor.LaxMonoidal.μ I G.X G.X ≫ I.map μ[G.X]) ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ I H.X H.X ≫ I.map μ[H.X] at h1
    rw [Functor.map_comp, Functor.map_comp, hMap]
    apply (cancel_epi (Functor.LaxMonoidal.μ I G.X G.X)).1
    rw [← Category.assoc, h1, ← Functor.LaxMonoidal.μ_natural_assoc, hMap]
  exact Grp.mkIso eDisc hOne hMul

private theorem liftGrpIsoFromHomotopyCategory_hom (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (G H : Grp (discreteObjectsCategory X))
    (e : (discreteObjectsInclusion X).obj G.X ≅ (discreteObjectsInclusion X).obj H.X)
    (he : letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
            preservesFiniteProducts_discreteObjectsInclusion hX
          letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
          letI := (discreteObjectsInclusion X).monObjObj G.X
          letI := (discreteObjectsInclusion X).monObjObj H.X
          IsMonHom e.hom) :
    (discreteObjectsInclusion X).map
        ((Grp.forget (discreteObjectsCategory X)).map
          (liftGrpIsoFromHomotopyCategory hX G H e he).hom) = e.hom :=
  (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary.some.map_preimage e.hom

/-- Given a pure Proposition 7.2.2.12 equivalence `em`, a discrete coefficient object `A_obj : 𝒢`
with underlying object `U.obj A_obj ≅ A`, a vertex `p : 1_X ⟶ y` of `EM_{m+1}(X)`, and a banding
`φ : π_{m+1}(y) ≅ y × A` of `y`, unconditionally constructs the classifying isomorphism
`Φ(p) ≅ A_obj` **in `𝒢`**. -/
def classifyingIsoOfBanding (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    {m : ℕ} {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    {U : 𝒢 ⥤ discreteObjectsCategory X} [U.Faithful]
    {toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)} [toGrp.Full] [toGrp.Faithful]
    {htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U}
    (em : PureProp72212Input hX m 𝒢 U toGrp htogrp)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_obj : 𝒢) (U_A_iso : U.obj A_obj ≅ HomotopyCategory.mk A)
    (p : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy =
      coprod.desc (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val)) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy))
      ((arrowEndpoint X 1).app (op ⦋0⦌) p.val)}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge))
    (band :
      letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
        (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
      GerbeBanding hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) A hqy hlimy hy₁ hy₂) :
    (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p)) ≅ A_obj := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let GA : Grp (discreteObjectsCategory X) := toGrp.obj A_obj
  letI : GrpObj ((discreteObjectsInclusion X).obj GA.X) :=
    (discreteObjectsInclusion X).grpObjObj
  let isoA_hX : (discreteObjectsInclusion X).obj GA.X ≅ HomotopyCategory.mk A.val :=
    (discreteObjectsInclusion X).mapIso (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
  letI grpA : GrpObj (HomotopyCategory.mk A.val) :=
    grpObjOfDiscreteIso hX A GA (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
  let ht : IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) p.val) :=
    pointedObjects_source_isFinal ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p.property⟩
  letI := band.piData.cartSlice
  letI := band.piData.grpObj
  let : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX ht P
  let : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI := constantSliceGrpObj hqy hlimy hy₁ hy₂
  let Gp_obj := (nerveHomotopyEquiv 𝒢).functor.obj
    ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p))
  let Gp : Grp (discreteObjectsCategory X) := toGrp.obj Gp_obj
  -- Composite isomorphism in `hX`: `I(Gp.X) ≅ I(U(Gp_obj)) ≅ p^*(π_n y) ≅ p^*(y × A) ≅ A ≅ I(GA.X)`.
  let e₁ : (discreteObjectsInclusion X).obj Gp.X ≅
      (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk band.piData.t) :=
    eqToIso (congrArg (discreteObjectsInclusion X).obj (Functor.congr_obj htogrp Gp_obj)) ≪≫
      em.fiberIso p band.piData P
  let e₂ : (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk band.piData.t) ≅
      (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk (overcategoryVertex πy₁)) :=
    (slicePullbackFibreFunctor P).mapIso band.iso
  let e₃ : (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk (overcategoryVertex πy₁)) ≅
      HomotopyCategory.mk A.val :=
    pullbackConstantSliceAtFinalIso ht P hqy hlimy hy₁ hy₂
  let e₄ : HomotopyCategory.mk A.val ≅ (discreteObjectsInclusion X).obj GA.X := isoA_hX.symm
  let eTotal : (discreteObjectsInclusion X).obj Gp.X ≅ (discreteObjectsInclusion X).obj GA.X :=
    e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄
  have he₁ : letI := (discreteObjectsInclusion X).monObjObj Gp.X
      letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk band.piData.t)
      IsMonHom e₁.hom :=
    em.fiberIso_isMonHom p band.piData P
  have he₂ : letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk band.piData.t)
      letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk (overcategoryVertex πy₁))
      IsMonHom e₂.hom := by
    have := band.isMonHom
    dsimp only [e₂, Functor.mapIso_hom]
    infer_instance
  have he₃ : letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk (overcategoryVertex πy₁))
      IsMonHom e₃.hom :=
    isMonHom_pullbackConstantSliceAtFinalIso hX ht P hqy hlimy hy₁ hy₂
  have he₄ : letI := (discreteObjectsInclusion X).monObjObj GA.X
      IsMonHom e₄.hom := by
    let := (discreteObjectsInclusion X).monObjObj GA.X
    have : IsMonHom isoA_hX.hom := isMonHom_grpObjOfIso isoA_hX
    dsimp only [e₄, Iso.symm_hom]
    infer_instance
  have heTotal : letI := (discreteObjectsInclusion X).monObjObj Gp.X
      letI := (discreteObjectsInclusion X).monObjObj GA.X
      IsMonHom eTotal.hom := by
    let := (discreteObjectsInclusion X).monObjObj Gp.X
    let := (discreteObjectsInclusion X).monObjObj GA.X
    let := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk band.piData.t)
    let := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk (overcategoryVertex πy₁))
    have := he₁; have := he₂; have := he₃; have := he₄
    dsimp only [eTotal, Iso.trans_hom]
    infer_instance
  let grpIso : toGrp.obj Gp_obj ≅ toGrp.obj A_obj :=
    liftGrpIsoFromHomotopyCategory hX Gp GA eTotal heTotal
  exact (Functor.FullyFaithful.ofFullyFaithful toGrp).preimageIso grpIso

/-- Explicit formula for the underlying morphism in `hX` of `classifyingIsoOfBanding`. -/
theorem classifyingIsoOfBanding_hom_val (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    {m : ℕ} {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    {U : 𝒢 ⥤ discreteObjectsCategory X} [U.Faithful]
    {toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)} [toGrp.Full] [toGrp.Faithful]
    {htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U}
    (em : PureProp72212Input hX m 𝒢 U toGrp htogrp)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_obj : 𝒢) (U_A_iso : U.obj A_obj ≅ HomotopyCategory.mk A)
    (p : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy =
      coprod.desc (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val)) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy))
      ((arrowEndpoint X 1).app (op ⦋0⦌) p.val)}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge))
    (band :
      letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
        (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
      GerbeBanding hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) A hqy hlimy hy₁ hy₂) :
    letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
      (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
    (discreteObjectsInclusion X).map
        (U.map (classifyingIsoOfBanding hX em A A_obj U_A_iso p hqy hlimy hy₁ hy₂ P band).hom ≫
          U_A_iso.hom) =
      (em.fiberIso p band.piData P).hom ≫
        (slicePullbackFibreFunctor P).map band.iso.hom ≫
        pullbackConstantSliceAtFinalHom P πy₁ πy₂ := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : GrpObj (HomotopyCategory.mk A.val) :=
    grpObjOfDiscreteIso hX A (toGrp.obj A_obj) (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
  let I := discreteObjectsInclusion X
  let ffI := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 X)).ordinary.some
  let Gp_obj := (nerveHomotopyEquiv 𝒢).functor.obj
    ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p))
  have hFG : (Grp.forget (discreteObjectsCategory X)).obj (toGrp.obj Gp_obj) = U.obj Gp_obj :=
    Functor.congr_obj htogrp Gp_obj
  have hFA : (Grp.forget (discreteObjectsCategory X)).obj (toGrp.obj A_obj) = U.obj A_obj :=
    Functor.congr_obj htogrp A_obj
  have hU_eq : U.map (classifyingIsoOfBanding hX em A A_obj U_A_iso p hqy hlimy hy₁ hy₂ P band).hom =
      eqToHom hFG.symm ≫
        (Grp.forget (discreteObjectsCategory X)).map
          (toGrp.map (classifyingIsoOfBanding hX em A A_obj U_A_iso p hqy hlimy hy₁ hy₂ P band).hom) ≫
        eqToHom hFA := by
    have h := Functor.congr_hom htogrp.symm
      (classifyingIsoOfBanding hX em A A_obj U_A_iso p hqy hlimy hy₁ hy₂ P band).hom
    simpa only [Functor.comp_map, Category.assoc] using h
  have htoGrp_hom :
      (discreteObjectsInclusion X).map ((Grp.forget (discreteObjectsCategory X)).map
        (toGrp.map (classifyingIsoOfBanding hX em A A_obj U_A_iso p hqy hlimy hy₁ hy₂ P band).hom)) =
      eqToHom (congrArg (discreteObjectsInclusion X).obj hFG) ≫
        (em.fiberIso p band.piData P).hom ≫
        (slicePullbackFibreFunctor P).map band.iso.hom ≫
        pullbackConstantSliceAtFinalHom P πy₁ πy₂ ≫
        (discreteObjectsInclusion X).map U_A_iso.inv ≫
        eqToHom (congrArg (discreteObjectsInclusion X).obj hFA.symm) := by
    have hpre : toGrp.map (classifyingIsoOfBanding hX em A A_obj U_A_iso p hqy hlimy hy₁ hy₂ P band).hom =
        (liftGrpIsoFromHomotopyCategory hX (toGrp.obj Gp_obj) (toGrp.obj A_obj) _ _).hom :=
      (Functor.FullyFaithful.ofFullyFaithful toGrp).map_preimage _
    have hPull_hom : (pullbackConstantSliceAtFinalIso
        (pointedObjects_source_isFinal ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p.property⟩)
        P hqy hlimy hy₁ hy₂).hom = pullbackConstantSliceAtFinalHom P πy₁ πy₂ := rfl
    rw [hpre, liftGrpIsoFromHomotopyCategory_hom]
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, hPull_hom, Category.assoc]
    congr 4
    exact (CategoryTheory.Functor.map_comp (discreteObjectsInclusion X) U_A_iso.inv
      (eqToIso (Functor.congr_obj htogrp A_obj)).inv).trans
      (congrArg ((discreteObjectsInclusion X).map U_A_iso.inv ≫ ·)
        (eqToHom_map (discreteObjectsInclusion X) (Functor.congr_obj htogrp A_obj).symm))
  have htail : ((discreteObjectsInclusion X).map U_A_iso.inv ≫
      eqToHom (congrArg (discreteObjectsInclusion X).obj hFA.symm)) ≫
      eqToHom (congrArg (discreteObjectsInclusion X).obj hFA) ≫
      (discreteObjectsInclusion X).map U_A_iso.hom = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl,
      Category.id_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
    exact (discreteObjectsInclusion X).map_id _
  rw [hU_eq]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc]
  rw [htoGrp_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hFinal {a b c d : X.HomotopyCategory} (f₁ : a ⟶ b) (f₂ : b ⟶ c) (f₃ : c ⟶ d)
      (g₁ : d ⟶ d) (hg : g₁ = 𝟙 d) :
      f₁ ≫ f₂ ≫ f₃ ≫ g₁ = f₁ ≫ f₂ ≫ f₃ := by
    rw [hg, Category.comp_id]
  exact hFinal _ _ _ _ htail

/-- **The printed slice endomorphism `A × K ≃ π_n K → f^*(π_n x) → A × K` of HTT Lemma 7.2.2.24**,
constructed unconditionally for any representative edge `e : Edge K x`, slice pullback `P` along
`e`, and arrow cone `Q` over `e`. -/
def inducedSliceEndOfEdge (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K x : X _⦋0⦌} (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (bandK : GerbeBanding hX m K A hqK hlimK hK₁ hK₂)
    (bandx : GerbeBanding hX m x A hqx hlimx hx₁ hx₂)
    {e : Edge K x} (P : SlicePullback (SSet.const K) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
    HomotopyCategory.mk (overcategoryVertex πK₁) ⟶ HomotopyCategory.mk (overcategoryVertex πK₁) :=
  bandK.iso.inv ≫
    canonicalSphereHomotopyGroupMap hX bandK.piData bandx.piData P hQ hlim₀ hlim₁ ≫
    homotopyCategoryMap P.functor bandx.iso.hom ≫
    pullbackConstantSliceMap P πx₁ πx₂ hqK hlimK hK₁ hK₂

/-- **The printed slice endomorphism `inducedSliceEndOfBanding f : K × A ⟶ K × A` in `h(X_{/K})`**
defined for any homotopy class `f : K ⟶ x` in `hX` by choosing any representative edge, slice
pullback, and sphere-cotensor arrow cone. By `inducedSliceEndOfEdge_eq_of_homMk_eq`, it is
independent of all choices. -/
def inducedSliceEndOfBanding (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K x : X _⦋0⦌} (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (bandK : GerbeBanding hX m K A hqK hlimK hK₁ hK₂)
    (bandx : GerbeBanding hX m x A hqx hlimx hx₁ hx₂)
    (f : HomotopyCategory.mk K ⟶ HomotopyCategory.mk x) :
    HomotopyCategory.mk (overcategoryVertex πK₁) ⟶ HomotopyCategory.mk (overcategoryVertex πK₁) :=
  let e := (exists_edge_of_homotopyCategory_hom f).choose
  let P := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e).some
  let hQspec := (exists_sphereCotensorArrowCone hX (m + 1) e).choose_spec
  inducedSliceEndOfEdge hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx P
    hQspec.1 hQspec.2.2.1 hQspec.2.2.2

/-- Computing `sliceSourceHom (inducedSliceEndOfEdge ...) ≫ homMk πK₂` directly in terms of
`canonicalSphereHomotopyGroupTotalMap` (eliminating `P` completely!). -/
theorem sliceSourceHom_inducedSliceEndOfEdge_comp (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K x : X _⦋0⦌} (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (bandK : GerbeBanding hX m K A hqK hlimK hK₁ hK₂)
    (bandx : GerbeBanding hX m x A hqx hlimx hx₁ hx₂)
    {e : Edge K x} (P : SlicePullback (SSet.const K) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K))).map
        (inducedSliceEndOfEdge hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx P hQ hlim₀ hlim₁) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πK₁)) ≫
      homMk πK₂ =
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K))).map bandK.iso.inv ≫
      canonicalSphereHomotopyGroupTotalMap hX bandK.piData bandx.piData hQ hlim₀ hlim₁ ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const x))).map bandx.iso.hom ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫
      homMk πx₂ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  unfold inducedSliceEndOfEdge
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [sliceSourceHom_pullbackConstantSliceMap_comp P πx₁ πx₂ hqK hlimK hK₁ hK₂]
  -- Naturality of `P.edge` on `bandx.iso.hom`!
  obtain ⟨eφ, heφ⟩ : ∃ eφ : Edge bandx.piData.t (overcategoryVertex πx₁),
      homMk eφ = bandx.iso.hom := exists_edge_of_homotopyCategory_hom bandx.iso.hom
  let πK := simplicialOvercategoryProjection (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let πx := simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hnat : homotopyCategoryMap πK (homotopyCategoryMap P.functor bandx.iso.hom) ≫
      homMk (P.edge (overcategoryVertex πx₁)) =
      homMk (P.edge bandx.piData.t) ≫ homotopyCategoryMap πx bandx.iso.hom := by
    rw [← heφ]
    exact (P.homMk_edge_naturality eφ).symm
  have hstep1 :
      homotopyCategoryMap πK bandK.iso.inv ≫
        homotopyCategoryMap πK
          (canonicalSphereHomotopyGroupMap hX bandK.piData bandx.piData P hQ hlim₀ hlim₁) ≫
        homotopyCategoryMap πK (homotopyCategoryMap P.functor bandx.iso.hom) ≫
        homMk (P.edge (overcategoryVertex πx₁)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫
        homMk πx₂ =
      homotopyCategoryMap πK bandK.iso.inv ≫
        homotopyCategoryMap πK
          (canonicalSphereHomotopyGroupMap hX bandK.piData bandx.piData P hQ hlim₀ hlim₁) ≫
        homMk (P.edge bandx.piData.t) ≫
        homotopyCategoryMap πx bandx.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫
        homMk πx₂ := by
    congr 1; congr 1
    rw [← Category.assoc, hnat, Category.assoc]
  have hstep2 :
      homotopyCategoryMap πK
          (canonicalSphereHomotopyGroupMap hX bandK.piData bandx.piData P hQ hlim₀ hlim₁) ≫
        homMk (P.edge bandx.piData.t) =
      canonicalSphereHomotopyGroupTotalMap hX bandK.piData bandx.piData hQ hlim₀ hlim₁ :=
    canonicalSphereHomotopyGroupMap_comp_edge hX bandK.piData bandx.piData P hQ hlim₀ hlim₁
  change homotopyCategoryMap πK bandK.iso.inv ≫
      homotopyCategoryMap πK
        (canonicalSphereHomotopyGroupMap hX bandK.piData bandx.piData P hQ hlim₀ hlim₁) ≫
      homotopyCategoryMap πK (homotopyCategoryMap P.functor bandx.iso.hom) ≫
      homMk (P.edge (overcategoryVertex πx₁)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫
      homMk πx₂ =
    homotopyCategoryMap πK bandK.iso.inv ≫
      canonicalSphereHomotopyGroupTotalMap hX bandK.piData bandx.piData hQ hlim₀ hlim₁ ≫
      homotopyCategoryMap πx bandx.iso.hom ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫
      homMk πx₂
  rw [hstep1]
  congr 1
  rw [← Category.assoc, hstep2]

/-- **Unconditional independence of `inducedSliceEndOfEdge` from `e`, `P`, `Q`** (for any `1`-connective
base `K`, e.g. any `(m + 1)`-gerbe). -/
theorem inducedSliceEndOfEdge_eq_of_homMk_eq (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K x : X _⦋0⦌}
    (hK : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    (bandK : GerbeBanding hX m K A hqK hlimK hK₁ hK₂)
    (bandx : GerbeBanding hX m x A hqx hlimx hx₁ hx₂)
    {e₁ e₂ : Edge K x} (he : homMk e₁ = homMk e₂)
    (P₁ : SlicePullback (SSet.const K) (SSet.const x) (SSet.yonedaEquiv.symm e₁.edge))
    (P₂ : SlicePullback (SSet.const K) (SSet.const x) (SSet.yonedaEquiv.symm e₂.edge))
    {Q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e₁))
    (hlim₁ : IsLimitDiagram Q₁)
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e₂))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1)) :
    inducedSliceEndOfEdge hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx P₁ hQ₁ hlim₁₀ hlim₁₁ =
      inducedSliceEndOfEdge hX A hqK hlimK hK₁ hK₂ hqx hlimx hx₁ hx₂ bandK bandx P₂ hQ₂ hlim₂₀ hlim₂₁ := by
  have := hK
  apply (constantSliceRepresentableEquiv hqK hlimK hK₁ hK₂
    (HomotopyCategory.mk (overcategoryVertex πK₁))).injective
  rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply,
    sliceSourceHom_inducedSliceEndOfEdge_comp, sliceSourceHom_inducedSliceEndOfEdge_comp]
  congr 1
  exact canonicalSphereHomotopyGroupTotalMap_comp_discrete_eq_of_homMk_eq hX
    (isTruncatedObject_zero_val A) bandK.piData bandx.piData he hQ₁ hlim₁ hlim₁₀ hlim₁₁
    hQ₂ hlim₂ hlim₂₀ hlim₂₁ _

private theorem inducedSliceEndOfBanding_eq_of_edge (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K' x' : X _⦋0⦌}
    (hKconn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K')
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK' : simplicialJoinInr _ _ ≫ qK' = coprod.desc (SSet.const K') (SSet.const A.val))
    (hlimK' : IsLimitDiagram qK')
    {πK₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) K'}
    {πK₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) A.val}
    (hK₁' : SSet.yonedaEquiv.symm πK₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK')
    (hK₂' : SSet.yonedaEquiv.symm πK₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK')
    {qx' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx' : simplicialJoinInr _ _ ≫ qx' = coprod.desc (SSet.const x') (SSet.const A.val))
    (hlimx' : IsLimitDiagram qx')
    {πx₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) x'}
    {πx₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) A.val}
    (hx₁' : SSet.yonedaEquiv.symm πx₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx')
    (hx₂' : SSet.yonedaEquiv.symm πx₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx')
    (bK' : GerbeBanding hX m K' A hqK' hlimK' hK₁' hK₂')
    (bx' : GerbeBanding hX m x' A hqx' hlimx' hx₁' hx₂')
    (f' : HomotopyCategory.mk K' ⟶ HomotopyCategory.mk x')
    {e' : Edge K' x'} (he' : homMk e' = f')
    (P' : SlicePullback (SSet.const K') (SSet.const x') (SSet.yonedaEquiv.symm e'.edge))
    {Q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ' : simplicialJoinInr _ _ ≫ Q' = SSet.const (arrowVertexOfEdge e'))
    (hlim' : IsLimitDiagram Q')
    (hlim₀' : IsLimitDiagram (Q' ≫ arrowEndpoint X 0))
    (hlim₁' : IsLimitDiagram (Q' ≫ arrowEndpoint X 1)) :
    inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' f' =
      inducedSliceEndOfEdge hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' P'
        hQ' hlim₀' hlim₁' := by
  unfold inducedSliceEndOfBanding
  let e₀ := (exists_edge_of_homotopyCategory_hom f').choose
  have he₀ : homMk e₀ = f' := (exists_edge_of_homotopyCategory_hom f').choose_spec
  let hQ₀ := (exists_sphereCotensorArrowCone hX (m + 1) e₀).choose_spec
  exact inducedSliceEndOfEdge_eq_of_homMk_eq hX hKconn A hqK' hlimK' hK₁' hK₂' hqx' hlimx'
    hx₁' hx₂' bK' bx' (he₀.trans he'.symm) _ P' hQ₀.1 hQ₀.2.1 hQ₀.2.2.1 hQ₀.2.2.2
    hQ' hlim' hlim₀' hlim₁'

private theorem pullback_compat_bridge_core (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {t K' x' : X _⦋0⦌} (htu : IsFinal X t)
    (hKconn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K')
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {eu : Edge t K'}
    (Pu' : SlicePullback (SSet.const t) (SSet.const K') (SSet.yonedaEquiv.symm eu.edge))
    {qK' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK' : simplicialJoinInr _ _ ≫ qK' = coprod.desc (SSet.const K') (SSet.const A.val))
    (hlimK' : IsLimitDiagram qK')
    {πK₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) K'}
    {πK₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) A.val}
    (hK₁' : SSet.yonedaEquiv.symm πK₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK')
    (hK₂' : SSet.yonedaEquiv.symm πK₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK')
    {qx' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx' : simplicialJoinInr _ _ ≫ qx' = coprod.desc (SSet.const x') (SSet.const A.val))
    (hlimx' : IsLimitDiagram qx')
    {πx₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) x'}
    {πx₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) A.val}
    (hx₁' : SSet.yonedaEquiv.symm πx₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx')
    (hx₂' : SSet.yonedaEquiv.symm πx₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx')
    (bK' : GerbeBanding hX m K' A hqK' hlimK' hK₁' hK₂')
    (bx' : GerbeBanding hX m x' A hqx' hlimx' hx₁' hx₂')
    (f' : HomotopyCategory.mk K' ⟶ HomotopyCategory.mk x')
    {e' : Edge K' x'} (he' : homMk e' = f')
    (P' : SlicePullback (SSet.const K') (SSet.const x') (SSet.yonedaEquiv.symm e'.edge))
    {Q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ' : simplicialJoinInr _ _ ≫ Q' = SSet.const (arrowVertexOfEdge e'))
    (hlim' : IsLimitDiagram Q')
    (hlim₀' : IsLimitDiagram (Q' ≫ arrowEndpoint X 0))
    (hlim₁' : IsLimitDiagram (Q' ≫ arrowEndpoint X 1)) :
    (pullbackConstantSliceAtFinalIso htu Pu' hqK' hlimK' hK₁' hK₂').inv ≫
      homMk (Pu'.edge (overcategoryVertex πK₁')) ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫
      sliceSourceHom (inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
        bK' bx' f') ≫ homMk πK₂' =
    (pullbackConstantSliceAtFinalIso htu Pu' hqK' hlimK' hK₁' hK₂').inv ≫
      (slicePullbackFibreFunctor Pu').map bK'.iso.inv ≫
      homMk (Pu'.edge bK'.piData.t) ≫
      canonicalSphereHomotopyGroupTotalMap hX bK'.piData bx'.piData hQ' hlim₀' hlim₁' ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const x'))).map bx'.iso.hom ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πx₁')) ≫
      homMk πx₂' := by
  let : (simplicialOvercategory (SSet.const K' : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [inducedSliceEndOfBanding_eq_of_edge hX hKconn A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
    bK' bx' f' he' P' hQ' hlim' hlim₀' hlim₁']
  congr 1
  have hsrc_cancel : eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫
      sliceSourceHom (inducedSliceEndOfEdge hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
        bK' bx' P' hQ' hlim₀' hlim₁') ≫ homMk πK₂' =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K'))).map
        (inducedSliceEndOfEdge hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
          bK' bx' P' hQ' hlim₀' hlim₁') ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫
      homMk πK₂' := by
    unfold sliceSourceHom
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact Category.assoc _ _ _
  rw [hsrc_cancel, sliceSourceHom_inducedSliceEndOfEdge_comp]
  obtain ⟨eInv, heInv⟩ : ∃ eInv : Edge (overcategoryVertex πK₁') bK'.piData.t,
      homMk eInv = bK'.iso.inv := exists_edge_of_homotopyCategory_hom bK'.iso.inv
  have hnat_u : homMk (Pu'.edge (overcategoryVertex πK₁')) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K'))).map bK'.iso.inv =
      (slicePullbackFibreFunctor Pu').map bK'.iso.inv ≫ homMk (Pu'.edge bK'.piData.t) := by
    rw [← heInv]
    exact Pu'.homMk_edge_naturality eInv
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hnat_u).trans (Category.assoc _ _ _))

private theorem sliceSourceHom_inducedSliceEndOfBanding_castBase (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K₁ K₂ x₁ x₂ : X _⦋0⦌} (hK : K₁ = K₂) (hx' : x₁ = x₂)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK₁ : simplicialJoinInr _ _ ≫ qK' = coprod.desc (SSet.const K₁) (SSet.const A.val))
    (hqK₂ : simplicialJoinInr _ _ ≫ qK' = coprod.desc (SSet.const K₂) (SSet.const A.val))
    (hlimK' : IsLimitDiagram qK')
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) K₁}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) A.val}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK')
    (hK₁' : SSet.yonedaEquiv.symm (πK₁.ofEq rfl hK).edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK')
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK')
    {qx' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx₁ : simplicialJoinInr _ _ ≫ qx' = coprod.desc (SSet.const x₁) (SSet.const A.val))
    (hqx₂ : simplicialJoinInr _ _ ≫ qx' = coprod.desc (SSet.const x₂) (SSet.const A.val))
    (hlimx' : IsLimitDiagram qx')
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) x₁}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) A.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx')
    (hx₁' : SSet.yonedaEquiv.symm (πx₁.ofEq rfl hx').edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx')
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx')
    (bK : GerbeBanding hX m K₁ A hqK₁ hlimK' hK₁ hK₂)
    (bx : GerbeBanding hX m x₁ A hqx₁ hlimx' hx₁ hx₂)
    (f₁ : HomotopyCategory.mk K₁ ⟶ HomotopyCategory.mk x₁) :
    sliceSourceHom (inducedSliceEndOfBanding hX A hqK₁ hlimK' hK₁ hK₂ hqx₁ hlimx' hx₁ hx₂ bK bx f₁) =
      sliceSourceHom (inducedSliceEndOfBanding hX A hqK₂ hlimK' (πK₁ := πK₁.ofEq rfl hK)
        hK₁' hK₂ hqx₂ hlimx' (πx₁ := πx₁.ofEq rfl hx') hx₁' hx₂
        (bK.castBase hK hqK₂) (bx.castBase hx' hqx₂)
        (eqToHom (congrArg HomotopyCategory.mk hK.symm) ≫ f₁ ≫
          eqToHom (congrArg HomotopyCategory.mk hx'))) := by
  subst hK hx'
  simp [GerbeBanding.castBase]
  rfl

/-- Algebraic closing step for `pullback_compat_of_pureProp72212`: combines the classifying-iso
evaluations, naturality of `em.fiberIso`, and the slice-pullback edge naturality. -/
private theorem pullback_compat_algebra
    {X : SSet.{u + 1}} [X.Quasicategory]
    {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X)
    {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    {A_obj G_u G_g : 𝒢}
    (U_A_iso : U.obj A_obj ≅ HomotopyCategory.mk A)
    (class_u : G_u ≅ A_obj) (class_g : G_g ≅ A_obj)
    (Fα : G_u ⟶ G_g)
    {a_u a_g b_u b_g c_u c_g : X.HomotopyCategory}
    (fib_u : (discreteObjectsInclusion X).obj (U.obj G_u) ≅ a_u)
    (fib_g : (discreteObjectsInclusion X).obj (U.obj G_g) ≅ a_g)
    (band_u : a_u ≅ b_u) (band_g : a_g ≅ b_g)
    (θu : b_u ≅ (discreteObjectsInclusion X).obj (HomotopyCategory.mk A))
    (θu_hom : b_u ⟶ (discreteObjectsInclusion X).obj (HomotopyCategory.mk A))
    (hθu : θu.hom = θu_hom)
    (θg : b_g ⟶ (discreteObjectsInclusion X).obj (HomotopyCategory.mk A))
    (edge_u : a_u ⟶ c_u) (edge_g : a_g ⟶ c_g)
    (totMap : c_u ⟶ c_g) (proj_g : c_g ⟶ (discreteObjectsInclusion X).obj (HomotopyCategory.mk A))
    (hRHS_u : (discreteObjectsInclusion X).map (U.map class_u.hom ≫ U_A_iso.hom) =
      fib_u.hom ≫ band_u.hom ≫ θu_hom)
    (hRHS_g : (discreteObjectsInclusion X).map (U.map class_g.hom ≫ U_A_iso.hom) =
      fib_g.hom ≫ band_g.hom ≫ θg)
    (hNat : fib_u.hom ≫ edge_u ≫ totMap =
      (discreteObjectsInclusion X).map (U.map Fα) ≫ fib_g.hom ≫ edge_g)
    (hEdge_g : band_g.hom ≫ θg = edge_g ≫ proj_g) :
    θu.inv ≫ band_u.inv ≫ edge_u ≫ totMap ≫ proj_g =
      discreteHomVal (U_A_iso.inv ≫ U.map (class_u.inv ≫ Fα ≫ class_g.hom) ≫ U_A_iso.hom) := by
  subst hθu
  have hInv_u : (discreteObjectsInclusion X).map (U_A_iso.inv ≫ U.map class_u.inv) =
      θu.inv ≫ band_u.inv ≫ fib_u.inv := by
    have h1 : (discreteObjectsInclusion X).map (U_A_iso.inv ≫ U.map class_u.inv) ≫
        (discreteObjectsInclusion X).map (U.map class_u.hom ≫ U_A_iso.hom) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc (U.map class_u.inv),
        ← U.map_comp, class_u.inv_hom_id, U.map_id, Category.id_comp, U_A_iso.inv_hom_id]
      exact (discreteObjectsInclusion X).map_id _
    have h2 : (θu.inv ≫ band_u.inv ≫ fib_u.inv) ≫ (fib_u.hom ≫ band_u.hom ≫ θu.hom) = 𝟙 _ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    have : IsIso (fib_u.hom ≫ band_u.hom ≫ θu.hom) := inferInstance
    apply (cancel_mono (fib_u.hom ≫ band_u.hom ≫ θu.hom)).1
    rw [h2, ← hRHS_u, h1]
  have hRHS_expand :
      discreteHomVal (U_A_iso.inv ≫ U.map (class_u.inv ≫ Fα ≫ class_g.hom) ≫ U_A_iso.hom) =
      (discreteObjectsInclusion X).map (U_A_iso.inv ≫ U.map class_u.inv) ≫
        (discreteObjectsInclusion X).map (U.map Fα) ≫
        (discreteObjectsInclusion X).map (U.map class_g.hom ≫ U_A_iso.hom) := by
    change (discreteObjectsInclusion X).map _ = _
    simp only [CategoryTheory.Functor.map_comp, U.map_comp, Category.assoc]
  rw [hRHS_expand, hInv_u, hRHS_g, hEdge_g]
  simp only [Category.assoc]
  rw [← Category.assoc ((discreteObjectsInclusion X).map (U.map Fα)),
    ← Category.assoc ((discreteObjectsInclusion X).map (U.map Fα) ≫ fib_g.hom),
    Category.assoc ((discreteObjectsInclusion X).map (U.map Fα)), ← hNat]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Bridge step for `pullback_compat_of_pureProp72212`: evaluates `su ≫ sliceSourceHom (inducedSliceEndOfBanding ... f) ≫ πA₂`
using `sliceSourceHom_inducedSliceEndOfBanding_castBase` and `pullback_compat_bridge_core`. -/
private theorem pullback_compat_bridge
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K K' x x' t : X _⦋0⦌} (hK : K = K') (hx : x = x')
    (ht : IsFinal X t) (hKconn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A.val)]
    {eu : Edge t K'}
    (Pu : SlicePullback (SSet.const t) (SSet.const K') (SSet.yonedaEquiv.symm eu.edge))
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const K) (SSet.const A.val))
    (hqA' : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const K') (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) K}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₁' : SSet.yonedaEquiv.symm (πA₁.ofEq rfl hK).edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hqAx' : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x') (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₁' : SSet.yonedaEquiv.symm (πAx₁.ofEq rfl hx).edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (bandK : GerbeBanding hX m K A hqA hlimA hA₁ hA₂)
    (bandx : GerbeBanding hX m x A hqAx hlimAx hAx₁ hAx₂)
    (f : HomotopyCategory.mk K ⟶ HomotopyCategory.mk x)
    (fRaw : HomotopyCategory.mk K' ⟶ HomotopyCategory.mk x')
    (hf_eq : eqToHom (congrArg HomotopyCategory.mk hK.symm) ≫ f ≫
      eqToHom (congrArg HomotopyCategory.mk hx) = fRaw)
    {eα : Edge K' x'} (heα : homMk eα = fRaw)
    {Qα : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQα : simplicialJoinInr _ _ ≫ Qα = SSet.const (arrowVertexOfEdge eα))
    (hlimQα : IsLimitDiagram Qα)
    (hlimQα₀ : IsLimitDiagram (Qα ≫ arrowEndpoint X 0))
    (hlimQα₁ : IsLimitDiagram (Qα ≫ arrowEndpoint X 1)) :
    let πA₁' := πA₁.ofEq rfl hK
    let πAx₁' := πAx₁.ofEq rfl hx
    let bandK' := bandK.castBase hK hqA'
    let bandx' := bandx.castBase hx hqAx'
    let θu := pullbackConstantSliceAtFinalIso ht Pu hqA' hlimA (πy₁ := πA₁') hA₁' hA₂
    (θu.inv ≫ homMk (Pu.edge (overcategoryVertex πA₁')) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πA₁'))) ≫
      sliceSourceHom (inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
        bandK bandx f) ≫ homMk πA₂ =
      θu.inv ≫
        ((slicePullbackFibreFunctor Pu).mapIso bandK'.iso).inv ≫
        homMk (Pu.edge bandK'.piData.t) ≫
        canonicalSphereHomotopyGroupTotalMap hX bandK'.piData bandx'.piData hQα hlimQα₀ hlimQα₁ ≫
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const x'))).map bandx'.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πAx₁')) ≫
        homMk πAx₂) := by
  have hK_eq := sliceSourceHom_inducedSliceEndOfBanding_castBase hX hK hx A
    hqA hqA' hlimA hA₁ hA₁' hA₂ hqAx hqAx' hlimAx hAx₁ hAx₁' hAx₂ bandK bandx f
  rw [hf_eq] at hK_eq
  have hKconn' : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K' := hK ▸ hKconn
  let Pα := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration eα).some
  dsimp only [Functor.mapIso_inv]
  rw [hK_eq]
  have hCore := pullback_compat_bridge_core hX ht hKconn' A Pu hqA' hlimA (πK₁' := πA₁.ofEq rfl hK) hA₁' hA₂
    hqAx' hlimAx (πx₁' := πAx₁.ofEq rfl hx) hAx₁' hAx₂
    (bandK.castBase hK hqA') (bandx.castBase hx hqAx') fRaw heα Pα hQα hlimQα hlimQα₀ hlimQα₁
  simp only [Category.assoc] at hCore ⊢
  exact (congrArg ((pullbackConstantSliceAtFinalIso ht Pu hqA' hlimA
      (πy₁ := πA₁.ofEq rfl hK) hA₁' hA₂).inv ≫ ·)
    (Category.assoc (homMk (Pu.edge (overcategoryVertex (πA₁.ofEq rfl hK)))) _ _)).trans hCore

/-- Edge-naturality helper for `pullback_compat_of_pureProp72212`. -/
private theorem pullback_compat_edge_g
    {X : SSet.{u + 1}} [X.Quasicategory]
    {t y : X _⦋0⦌} {e : Edge t y}
    (P : SlicePullback (SSet.const t) (SSet.const y) (SSet.yonedaEquiv.symm e.edge))
    {A_val : X _⦋0⦌} {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    {π₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) y}
    {π₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) A_val}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (φ :
      letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk v ≅ HomotopyCategory.mk (overcategoryVertex π₁)) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ((slicePullbackFibreFunctor P).mapIso φ).hom ≫ pullbackConstantSliceAtFinalHom P π₁ π₂ =
      homMk (P.edge v) ≫
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map φ.hom ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex π₁)) ≫
        homMk π₂) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨eφ, heφ⟩ := exists_edge_of_homotopyCategory_hom φ.hom
  have hnat : (slicePullbackFibreFunctor P).map φ.hom ≫ homMk (P.edge (overcategoryVertex π₁)) =
      homMk (P.edge v) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map φ.hom := by
    rw [← heφ]
    exact (P.homMk_edge_naturality eφ).symm
  have hstep := congrArg (· ≫ (eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex π₁)) ≫ homMk π₂)) hnat
  exact (Category.assoc _ _ _).symm.trans (hstep.trans (Category.assoc _ _ _))

/-- Standalone proof of the `pullback_compat` obligation of `BandedGerbeEMInput` from pure
HTT Proposition 7.2.2.12 and the printed gerbe bandings, parameterized directly by two
Eilenberg-MacLane vertices `p_u, p_g` and opaque classifying isomorphisms so elaboration is fast. -/
private theorem pullback_compat_of_pureProp72212
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ) {K x : X _⦋0⦌}
    (hKconn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) K}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    (em : PureProp72212Input hX m 𝒢 U toGrp htogrp)
    (A_obj : 𝒢) (U_A_iso : U.obj A_obj ≅ HomotopyCategory.mk A)
    (bandK : GerbeBanding hX m K A hqA hlimA hA₁ hA₂)
    (bandx : GerbeBanding hX m x A hqAx hlimAx hAx₁ hAx₂)
    (p_u p_g : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    (huTgt : (arrowEndpoint X 1).app (op ⦋0⦌) p_u.val = K)
    (hgTgt : (arrowEndpoint X 1).app (op ⦋0⦌) p_g.val = x)
    (hqA_u : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p_u.val)) (SSet.const A.val))
    (hqAx_g : simplicialJoinInr _ _ ≫ qAx =
      coprod.desc (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p_g.val)) (SSet.const A.val))
    (Pu : SlicePullback
      (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p_u.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p_u.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p_u.val).edge))
    (Pg : SlicePullback
      (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p_g.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p_g.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p_g.val).edge))
    (class_u : (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p_u)) ≅ A_obj)
    (class_g : (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p_g)) ≅ A_obj)
    (hRHS_u :
      let bandK_u := bandK.castBase huTgt.symm hqA_u
      (discreteObjectsInclusion X).map (U.map class_u.hom ≫ U_A_iso.hom) =
        (em.fiberIso p_u bandK_u.piData Pu).hom ≫
          (slicePullbackFibreFunctor Pu).map bandK_u.iso.hom ≫
          pullbackConstantSliceAtFinalHom Pu (πA₁.ofEq rfl huTgt.symm) πA₂)
    (hRHS_g :
      let bandx_g := bandx.castBase hgTgt.symm hqAx_g
      (discreteObjectsInclusion X).map (U.map class_g.hom ≫ U_A_iso.hom) =
        (em.fiberIso p_g bandx_g.piData Pg).hom ≫
          (slicePullbackFibreFunctor Pg).map bandx_g.iso.hom ≫
          pullbackConstantSliceAtFinalHom Pg (πAx₁.ofEq rfl hgTgt.symm) πAx₂)
    (α : HomotopyCategory.mk p_u ⟶ HomotopyCategory.mk p_g) :
    constantSliceHomEquiv hX hKconn (isTruncatedObject_zero_val A) hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂
        (inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx
          (eqToHom ((congrArg HomotopyCategory.mk huTgt.symm).trans
              (SSet.mapHomotopyCategory_obj_mk
                ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1) p_u).symm) ≫
            (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)).map α ≫
            eqToHom ((SSet.mapHomotopyCategory_obj_mk
                ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1) p_g).trans
              (congrArg HomotopyCategory.mk hgTgt)))) =
      discreteHomVal (U_A_iso.inv ≫
        U.map (class_u.inv ≫
          (nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory em.F).map α) ≫
          class_g.hom) ≫
        U_A_iso.hom) := by
  have hA₁_u : SSet.yonedaEquiv.symm (πA₁.ofEq rfl huTgt.symm).edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA := hA₁
  have hAx₁_g : SSet.yonedaEquiv.symm (πAx₁.ofEq rfl hgTgt.symm).edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx := hAx₁
  have htu : IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) p_u.val) :=
    pointedObjects_source_isFinal ⟨p_u.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p_u.property⟩
  let θu := pullbackConstantSliceAtFinalIso htu Pu hqA_u hlimA (πy₁ := πA₁.ofEq rfl huTgt.symm)
    hA₁_u hA₂
  let su := θu.inv ≫ homMk (Pu.edge (overcategoryVertex (πA₁.ofEq rfl huTgt.symm))) ≫
    eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex (πA₁.ofEq rfl huTgt.symm)))
  have hsu : su ≫ homMk πA₂ = 𝟙 (HomotopyCategory.mk A.val) := by
    have hAssoc : su ≫ homMk πA₂ = θu.inv ≫ pullbackConstantSliceAtFinalHom Pu (πA₁.ofEq rfl huTgt.symm) πA₂ := by
      dsimp only [su, pullbackConstantSliceAtFinalHom]; rw [Category.assoc]; congr 1; exact Category.assoc _ _ _
    exact hAssoc.trans θu.inv_hom_id
  let fRaw : HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p_u.val) ⟶
      HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p_g.val) :=
    homotopyCategoryMap ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1) α
  obtain ⟨eα, heα⟩ := exists_edge_of_homotopyCategory_hom fRaw
  obtain ⟨Qα, hQα, hlimQα, hlimQα₀, hlimQα₁⟩ := exists_sphereCotensorArrowCone hX (m + 1) eα
  let f := eqToHom ((congrArg HomotopyCategory.mk huTgt.symm).trans
      (SSet.mapHomotopyCategory_obj_mk
        ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1) p_u).symm) ≫
    (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)).map α ≫
    eqToHom ((SSet.mapHomotopyCategory_obj_mk
        ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1) p_g).trans
      (congrArg HomotopyCategory.mk hgTgt))
  have hf_eq : eqToHom (congrArg HomotopyCategory.mk huTgt) ≫ f ≫
      eqToHom (congrArg HomotopyCategory.mk hgTgt.symm) = fRaw := by
    dsimp only [f, fRaw, homotopyCategoryMap]
    have hCancel {a₁ a₂ b₁ b₂ : X.HomotopyCategory} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (m : a₁ ⟶ b₂) (ha' : a₂ = a₁) (hb' : b₂ = b₁) :
        eqToHom ha ≫ (eqToHom ha' ≫ m ≫ eqToHom hb') ≫ eqToHom hb = m := by subst ha hb; simp
    exact hCancel _ _ _ _ _
  let bandK_u := bandK.castBase huTgt.symm hqA_u
  let bandx_g := bandx.castBase hgTgt.symm hqAx_g
  have hStep1 := constantSliceHomEquiv_eq_of_section hX hKconn (isTruncatedObject_zero_val A)
    hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ su hsu
    (inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f)
  have hStep2 := pullback_compat_bridge hX huTgt.symm hgTgt.symm htu hKconn A Pu hqA hqA_u hlimA
    hA₁ hA₁_u hA₂ hqAx hqAx_g hlimAx hAx₁ hAx₁_g hAx₂ bandK bandx f fRaw hf_eq heα
    hQα hlimQα hlimQα₀ hlimQα₁
  have hStep3 := pullback_compat_algebra U U_A_iso class_u class_g
    ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory em.F).map α))
    (em.fiberIso p_u bandK_u.piData Pu) (em.fiberIso p_g bandx_g.piData Pg)
    ((slicePullbackFibreFunctor Pu).mapIso bandK_u.iso)
    ((slicePullbackFibreFunctor Pg).mapIso bandx_g.iso)
    θu (pullbackConstantSliceAtFinalHom Pu (πA₁.ofEq rfl huTgt.symm) πA₂) rfl
    (pullbackConstantSliceAtFinalHom Pg (πAx₁.ofEq rfl hgTgt.symm) πAx₂)
    (homMk (Pu.edge bandK_u.piData.t)) (homMk (Pg.edge bandx_g.piData.t))
    (canonicalSphereHomotopyGroupTotalMap hX bandK_u.piData bandx_g.piData hQα hlimQα₀ hlimQα₁)
    ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p_g.val)))).map bandx_g.iso.hom ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex (πAx₁.ofEq rfl hgTgt.symm))) ≫
      homMk πAx₂)
    hRHS_u hRHS_g
    (em.fiberIso_naturality α bandK_u.piData bandx_g.piData Pu Pg heα hQα hlimQα₀ hlimQα₁)
    (pullback_compat_edge_g Pg bandx_g.iso)
  exact hStep1.trans (hStep2.trans hStep3)

/-- **Main adapter (discharging banding compatibility in `BandedGerbeEMInput`).**
Builds `HigherToposTheory.BandedGerbeMappingSpaces.BandedGerbeEMInput` from:
1. `PureProp72212Input` (the HTT Proposition 7.2.2.12 equivalence together with the `fiberIso` /
   `fiberIso_isMonHom` / `fiberIso_naturality` compatibility data against this module's
   sphere-homotopy maps; an adapter from a standalone Proposition 7.2.2.12 formalization is still
   needed), and
2. The printed gerbe bandings `bandK : π_{m+1}(K) ≃ K × A` and `bandx : π_{m+1}(x) ≃ x × A`
   (`GerbeBanding`),
discharging all four banding-compatibility obligations (`classifyingIso_u`, `classifyingIso_g`,
`inducedSliceEnd`, `pullback_compat`) unconditionally. -/
def bandedGerbeEMInputOfPureProp72212
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ) (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    (em : PureProp72212Input hX m 𝒢 U toGrp htogrp)
    (A_obj : 𝒢) (U_A_iso : U.obj A_obj ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
        (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
      GerbeBanding hX m (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
        (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
      GerbeBanding hX m x A hqAx hlimAx hAx₁ hAx₂) :
    BandedGerbeEMInput hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U :=
  letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX
  letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI : GrpObj (HomotopyCategory.mk A.val) :=
    grpObjOfDiscreteIso hX A (toGrp.obj A_obj) (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
  let uEM := emVertexOfSliceArrow u u ht rfl hu
  have huTgt : (arrowEndpoint X 1).app (op ⦋0⦌) uEM.val = SSet.yonedaEquiv (targetPoint ≫ u) :=
    arrowEndpoint_one_emVertexOfSliceArrow u u ht rfl hu
  let Pu := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
    (arrowVertexEdge uEM.val)).some
  have hqA_u : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) uEM.val)) (SSet.const A.val) := by
    rw [huTgt]; exact hqA
  let class_u := classifyingIsoOfBanding hX em A A_obj U_A_iso uEM hqA_u hlimA
    (πy₁ := πA₁.ofEq rfl huTgt.symm) (by exact hA₁) hA₂ Pu (bandK.castBase huTgt.symm hqA_u)
  let Pg (g : ArrowShape.{u + 1} ⟶ X)
      (h : UndercategoryMappingFiber.sourcePoint ≫ g = UndercategoryMappingFiber.sourcePoint ≫ u)
      (hy : targetPoint ≫ g = SSet.const x) :=
    (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
      (arrowVertexEdge (emVertexOfSliceArrow (n := m + 1) u g ht h
        (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).val)).some
  let class_g (g : ArrowShape.{u + 1} ⟶ X)
      (h : UndercategoryMappingFiber.sourcePoint ≫ g = UndercategoryMappingFiber.sourcePoint ≫ u)
      (hy : targetPoint ≫ g = SSet.const x) :=
    let gEM := emVertexOfSliceArrow (n := m + 1) u g ht h
      (by rw [hy, SSet.yonedaEquiv_const]; exact hx)
    have hgTgt : (arrowEndpoint X 1).app (op ⦋0⦌) gEM.val = x :=
      (arrowEndpoint_one_emVertexOfSliceArrow (n := m + 1) u g ht h
        (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).trans (by rw [hy, SSet.yonedaEquiv_const])
    have hqAx_g : simplicialJoinInr _ _ ≫ qAx =
        coprod.desc (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) gEM.val)) (SSet.const A.val) := by
      rw [hgTgt]; exact hqAx
    classifyingIsoOfBanding hX em A A_obj U_A_iso gEM hqAx_g hlimAx
      (πy₁ := πAx₁.ofEq rfl hgTgt.symm) (by exact hAx₁) hAx₂ (Pg g h hy) (bandx.castBase hgTgt.symm hqAx_g)
  { F := em.F
    isEquiv := em.isEquiv
    A_obj := A_obj
    U_A_iso := U_A_iso
    classifyingIso_u := class_u
    classifyingIso_g := class_g
    inducedSliceEnd := inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
      bandK bandx
    pullback_compat := fun g h hy α ↦ by
      let gEM := emVertexOfSliceArrow (n := m + 1) u g ht h
        (by rw [hy, SSet.yonedaEquiv_const]; exact hx)
      have hgTgt : (arrowEndpoint X 1).app (op ⦋0⦌) gEM.val = x :=
        (arrowEndpoint_one_emVertexOfSliceArrow (n := m + 1) u g ht h
          (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).trans (by rw [hy, SSet.yonedaEquiv_const])
      have hqAx_g : simplicialJoinInr _ _ ≫ qAx =
          coprod.desc (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) gEM.val)) (SSet.const A.val) := by
        rw [hgTgt]; exact hqAx
      exact pullback_compat_of_pureProp72212 hX m (isNConnectiveObject_one_of_isGerbe_succ hu) A
        hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ 𝒢 U toGrp htogrp em A_obj U_A_iso
        bandK bandx uEM gEM huTgt hgTgt hqA_u hqAx_g Pu (Pg g h hy)
        class_u (class_g g h hy)
        (classifyingIsoOfBanding_hom_val hX em A A_obj U_A_iso uEM hqA_u hlimA
          (πy₁ := πA₁.ofEq rfl huTgt.symm) (by exact hA₁) hA₂ Pu (bandK.castBase huTgt.symm hqA_u))
        (classifyingIsoOfBanding_hom_val hX em A A_obj U_A_iso gEM hqAx_g hlimAx
          (πy₁ := πAx₁.ofEq rfl hgTgt.symm) (by exact hAx₁) hAx₂ (Pg g h hy)
          (bandx.castBase hgTgt.symm hqAx_g))
        α }

/-- **HTT Lemma 7.2.2.24 (trivial Kan fibration), from Proposition 7.2.2.12 together with
`fiberIso` compatibility data (`PureProp72212Input`) and `GerbeBanding`.** -/
theorem rlp_monomorphisms_bandedGerbePrecomposition_of_prop72212
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ) (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    (em : PureProp72212Input hX m 𝒢 U toGrp htogrp)
    (A_obj : 𝒢) (U_A_iso : U.obj A_obj ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
        (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
      GerbeBanding hX m (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
        (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
      GerbeBanding hX m x A hqAx hlimAx hAx₁ hAx₂) :
    (monomorphisms SSet.{u + 1}).rlp
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (bandedGerbeEMInputOfPureProp72212 hX m u x ht hu hx A hqA hlimA hA₁ hA₂
            hqAx hlimAx hAx₁ hAx₂ 𝒢 U toGrp htogrp em A_obj U_A_iso bandK bandx).homPred)) :=
  rlp_monomorphisms_bandedGerbePrecomposition hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U
    (bandedGerbeEMInputOfPureProp72212 hX m u x ht hu hx A hqA hlimA hA₁ hA₂
      hqAx hlimAx hAx₁ hAx₂ 𝒢 U toGrp htogrp em A_obj U_A_iso bandK bandx)

/-- **HTT Lemma 7.2.2.24 (homotopy equivalence), from Proposition 7.2.2.12 together with
`fiberIso` compatibility data (`PureProp72212Input`) and `GerbeBanding`.** -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition_of_prop72212
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ) (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    (em : PureProp72212Input hX m 𝒢 U toGrp htogrp)
    (A_obj : 𝒢) (U_A_iso : U.obj A_obj ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
        (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
      GerbeBanding hX m (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A (toGrp.obj A_obj)
        (eqToIso (Functor.congr_obj htogrp A_obj) ≪≫ U_A_iso)
      GerbeBanding hX m x A hqAx hlimAx hAx₁ hAx₂) :
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (bandedGerbeEMInputOfPureProp72212 hX m u x ht hu hx A hqA hlimA hA₁ hA₂
            hqAx hlimAx hAx₁ hAx₂ 𝒢 U toGrp htogrp em A_obj U_A_iso bandK bandx).homPred)) :=
  hasSimplicialHomotopyInverse_bandedGerbePrecomposition hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U
    (bandedGerbeEMInputOfPureProp72212 hX m u x ht hu hx A hqA hlimA hA₁ hA₂
      hqAx hlimAx hAx₁ hAx₂ 𝒢 U toGrp htogrp em A_obj U_A_iso bandK bandx)

theorem eqToIso_refl_trans_hom {C : Type*} [Category C] {X Y : C} (h : X = X) (e : X ≅ Y) :
    (eqToIso h ≪≫ e).hom = e.hom := by
  simp

/-- **HTT Lemma 7.2.2.24 for `n = 1` with `𝒢 = Grp(Disc(X))`, from Proposition 7.2.2.12(2)
together with `fiberIso` compatibility data (`PureProp72212GrpInput`) and `GerbeBanding`.** -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp_of_prop72212
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe 1 x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (em : PureProp72212GrpInput hX)
    (A_obj : Grp (discreteObjectsCategory X))
    (U_A_iso : A_obj.X ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      GerbeBanding hX 0 (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      GerbeBanding hX 0 x A hqAx hlimAx hAx₁ hAx₂) :
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (bandedGerbeEMInputOfPureProp72212 hX 0 u x ht hu hx A hqA hlimA hA₁ hA₂
            hqAx hlimAx hAx₁ hAx₂ (Grp (discreteObjectsCategory X))
            (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl em A_obj U_A_iso
            ((grpObjOfDiscreteIso_eq_of_hom_eq hX A A_obj
              (eqToIso_refl_trans_hom
                (Functor.congr_obj
                  (rfl : 𝟭 (Grp (discreteObjectsCategory X)) ⋙ Grp.forget _ = Grp.forget _) A_obj)
                U_A_iso)).symm ▸ bandK)
            ((grpObjOfDiscreteIso_eq_of_hom_eq hX A A_obj
              (eqToIso_refl_trans_hom
                (Functor.congr_obj
                  (rfl : 𝟭 (Grp (discreteObjectsCategory X)) ⋙ Grp.forget _ = Grp.forget _) A_obj)
                U_A_iso)).symm ▸ bandx)).homPred)) :=
  hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp hX u x ht hu hx A hqA hlimA hA₁ hA₂
    (bandedGerbeEMInputOfPureProp72212 hX 0 u x ht hu hx A hqA hlimA hA₁ hA₂
      hqAx hlimAx hAx₁ hAx₂ (Grp (discreteObjectsCategory X))
      (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl em A_obj U_A_iso
      ((grpObjOfDiscreteIso_eq_of_hom_eq hX A A_obj
        (eqToIso_refl_trans_hom
          (Functor.congr_obj
            (rfl : 𝟭 (Grp (discreteObjectsCategory X)) ⋙ Grp.forget _ = Grp.forget _) A_obj)
          U_A_iso)).symm ▸ bandK)
      ((grpObjOfDiscreteIso_eq_of_hom_eq hX A A_obj
        (eqToIso_refl_trans_hom
          (Functor.congr_obj
            (rfl : 𝟭 (Grp (discreteObjectsCategory X)) ⋙ Grp.forget _ = Grp.forget _) A_obj)
          U_A_iso)).symm ▸ bandx))

/-- **HTT Lemma 7.2.2.24 for `n = m + 2 ≥ 2` with `𝒢 = CommGrp(Disc(X))`, from
Proposition 7.2.2.12(3) together with `fiberIso` compatibility data (`PureProp72212CommGrpInput`)
and `GerbeBanding`.** -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition_commGrp_of_prop72212
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 2) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (em : PureProp72212CommGrpInput hX m)
    (A_obj : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_obj.X ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      GerbeBanding hX (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      GerbeBanding hX (m + 1) x A hqAx hlimAx hAx₁ hAx₂) :
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (bandedGerbeEMInputOfPureProp72212 hX (m + 1) u x ht hu hx A hqA hlimA hA₁ hA₂
            hqAx hlimAx hAx₁ hAx₂ (CommGrp (discreteObjectsCategory X))
            (CommGrp.forget (discreteObjectsCategory X))
            (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl em A_obj U_A_iso
            ((grpObjOfDiscreteIso_eq_of_hom_eq hX A ((CommGrp.forget₂Grp _).obj A_obj)
              (eqToIso_refl_trans_hom
                (Functor.congr_obj
                  (rfl : CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ Grp.forget _ =
                    CommGrp.forget _) A_obj)
                U_A_iso)).symm ▸ bandK)
            ((grpObjOfDiscreteIso_eq_of_hom_eq hX A ((CommGrp.forget₂Grp _).obj A_obj)
              (eqToIso_refl_trans_hom
                (Functor.congr_obj
                  (rfl : CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ Grp.forget _ =
                    CommGrp.forget _) A_obj)
                U_A_iso)).symm ▸ bandx)).homPred)) :=
  hasSimplicialHomotopyInverse_bandedGerbePrecomposition_commGrp hX m u x ht hu hx A hqA hlimA
    hA₁ hA₂
    (bandedGerbeEMInputOfPureProp72212 hX (m + 1) u x ht hu hx A hqA hlimA hA₁ hA₂
      hqAx hlimAx hAx₁ hAx₂ (CommGrp (discreteObjectsCategory X))
      (CommGrp.forget (discreteObjectsCategory X))
      (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl em A_obj U_A_iso
      ((grpObjOfDiscreteIso_eq_of_hom_eq hX A ((CommGrp.forget₂Grp _).obj A_obj)
        (eqToIso_refl_trans_hom
          (Functor.congr_obj
            (rfl : CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ Grp.forget _ =
              CommGrp.forget _) A_obj)
          U_A_iso)).symm ▸ bandK)
      ((grpObjOfDiscreteIso_eq_of_hom_eq hX A ((CommGrp.forget₂Grp _).obj A_obj)
        (eqToIso_refl_trans_hom
          (Functor.congr_obj
            (rfl : CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ Grp.forget _ =
              CommGrp.forget _) A_obj)
          U_A_iso)).symm ▸ bandx))

end BandedGerbeAdapter

end

end HigherToposTheory.BandedGerbeCompatibility
