module

import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.NerveTriangleLifts
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Foundations.NaturalMonoidStructures
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowCones
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SlicePullbackConeFace
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceIsoConeFace

import all HigherToposTheory.Chapter7.RelativeBandFunctor.ProjectedRightCone
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceFaceBoundaryComparisons

/-! # Comparing the relative sphere map in a slice

After factoring through a base pullback, the coherent cotensor map is computed in a single slice.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    boundaryLastVertex componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    componentSubcomplex_kanComplex cylinderMappingFiberComponentsEquiv_mk
    cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv
    cylinderToPrefixPointJoin_zero_comp_std exists_edge_of_homotopyCategory_hom
    factors_componentSubcomplex_iff hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    leftMappingSpace leftMappingSpaceHomEquiv leftMappingSpaceHomEquiv_naturality
    leftMappingSpaceMap leftMappingSpaceMap_comp leftMappingSpaceMap_homEquiv
    leftMappingSpaceMap_id leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber_computation leftMappingSpace_kanComplex
    mem_componentSubcomplex_iff mem_componentSubcomplex_obj_zero rightFibrations)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compute the factored sphere map using a triangle with the three specified faces. -/
private theorem cotensorOverEdge_factor_from_triangle {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge))
    {Q_ι : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))}
    (hQ_ι : simplicialJoinInr _ _ ≫ Q_ι =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge (gerbeEdgeSliceEdge s P)))
    (_hQ_ι_lim : IsLimitDiagram Q_ι)
    (hQ_ι_lim₀ : IsLimitDiagram (Q_ι ≫ arrowEndpoint _ 0))
    (hQ_ι_lim₁ : IsLimitDiagram (Q_ι ≫ arrowEndpoint _ 1)) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u
    let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    let D_f := gerbeBandDescentData hX m f_u
    let D_g := gerbeBandDescentData hX m g_u
    have hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) =
        SSet.const (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) := by
      rw [← Category.assoc, D_g.hq, SSet.const_comp]
    have hApex_f : D_f.cotensorApex =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ D_f.q) :=
      projection_cotensorEvaluation_eq_limitConeApex D_f.q D_f.hq (boundaryLastVertex (m + 2))
    have hApex_g : P.functor.app (op ⦋0⦌) D_g.cotensorApex =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (D_g.q ≫ P.functor)) := by
      dsimp only [D_g, GerbeBandDescentData.cotensorApex]
      rw [projection_cotensorEvaluation_eq_limitConeApex D_g.q D_g.hq (boundaryLastVertex (m + 2))]
      dsimp only [limitConeApex]
      exact (SSet.yonedaEquiv_comp _ P.functor).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    let e := s.map (unbandedGerbesTarget X (m + 2))
    let e_ι := gerbeEdgeSliceEdge s P
    let _f_s := unbandedGerbeSliceVertex f_u
    let g_s := unbandedGerbeSliceVertex g_u
    ∀ (τInt : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1])
      (σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (α_e : Edge.CompStruct (Edge.id S) e e)
      (_hσ_tgt : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm α_e.simplex)
      (p_tri : ArrowsOverTriangle α_e ⟶ ArrowsOver e)
      (_hp_tri_arrow : p_tri ≫ ArrowsOver.toArrow e = ArrowsOverTriangle.toArrow α_e)
      (_hp_tri_interval : p_tri ≫ ArrowsOver.toInterval e =
        ArrowsOverTriangle.toTriangle α_e ≫ τInt)
      (_hτInt_d2 : stdSimplex.δ (2 : Fin 3) ≫ τInt = SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (_hp_tri_d0 : ArrowsOverTriangle.ofEdge₁₂ α_e ≫ p_tri = 𝟙 (ArrowsOver e))
      (_hp_tri_d1 : ArrowsOverTriangle.ofEdge₀₂ α_e ≫ p_tri = 𝟙 (ArrowsOver e))
      (_hp_tri_v0 : ArrowsOverTriangle.ofVertex₀ α_e ≫ p_tri = ArrowsOver.ofSource e)
      (_hp_tri_v1 : ArrowsOverTriangle.ofVertex₁ α_e ≫ p_tri = ArrowsOver.ofSource e)
      (_hp_tri_v2 : ArrowsOverTriangle.ofVertex₂ α_e ≫ p_tri = ArrowsOver.ofTarget e)
      (_hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ =
        SSet.yonedaEquiv.symm e_ι.edge ≫ overcategoryArrow (SSet.const S))
      (_hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = IntervalCorrespondence.intervalEdge g_s ≫ P.square)
      (_hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
        SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)),
    let c₀ := eqToHom (congrArg HomotopyCategory.mk hApex_f)
    let c₁ := (limitConeApexIso D_f.hq D_f.hlim
      (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀).hom
    let w := homMk (sphereCotensorApexEdge Q_ι)
    let b := (limitConeApexIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
      hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hApex_g.symm)
    let f₀ := c₀ ≫ c₁ ≫ w ≫ b
    P.factorOverEdge (cotensorOverEdge hX m s) = f₀ := by
  intro S Y _ _ D_f D_g hq_gP hApex_f hApex_g e e_ι f_s g_s τInt σ α_e hσ_tgt p_tri
    hp_tri_arrow hp_tri_interval hτInt_d2 hp_tri_d0 hp_tri_d1 hp_tri_v0 hp_tri_v1 hp_tri_v2 hδ₂ hδ₀ hδ₁ c₀ c₁ w b f₀
  let F := ArrowsOver.ofSource e
  let g₀ := homMk (P.overEdge D_g.cotensorApex)
  obtain ⟨R, hR, hRfaces⟩ := exists_triangleRightCone hX m σ
  have hRface (k : Fin 3) : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X k) =
      arrowEdgeRightDiagram m (stdSimplex.δ k ≫ σ) := by
    rw [← Category.assoc, hR, Category.assoc, arrowEdgeRightDiagram]
    congr 1
  -- Evaluate endpoints of `arrowEdgeRightDiagram m (stdSimplex.δ k ≫ σ)`.
  have hEnd_d2_0 : arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const f_s) := by
    have hv0 : ((SSet.yonedaEquiv.symm e_ι.edge ≫ overcategoryArrow (SSet.const S)).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0) = (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) f_s := by
      change (overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm e_ι.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [SlicePullback.edge_app_zero]
    rw [hδ₂, arrowEdgeRightDiagram_eval, hv0, overcategoryJoinDiagram_const_eq]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
  have hEnd_d2_1 : arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const (P.functor.app (op ⦋0⦌) g_s)) := by
    have hv1 : ((SSet.yonedaEquiv.symm e_ι.edge ≫ overcategoryArrow (SSet.const S)).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1) =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) g_s) := by
      change (overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm e_ι.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
      rw [SlicePullback.edge_app_one]
    rw [hδ₂, arrowEdgeRightDiagram_eval, hv1, overcategoryJoinDiagram_const_eq]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
  have hEnd_d0_0 : arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const (P.functor.app (op ⦋0⦌) g_s)) := by
    have hv0 : ((IntervalCorrespondence.intervalEdge g_s ≫ P.square).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0) =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) g_s) := by
      have h := congrArg SSet.yonedaEquiv (show (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
            (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ IntervalCorrespondence.intervalEdge g_s ≫ P.square =
          SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) g_s)) by
        rw [← Category.assoc, ← stdSimplex.δ_one_eq_const, SlicePullback.δ_one_intervalEdge,
          Category.assoc, P.square_zero, SSet.const_comp]; rfl)
      rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    rw [hδ₀, arrowEdgeRightDiagram_eval, hv0, overcategoryJoinDiagram_const_eq]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
  have hEnd_d0_1 : arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const Y) (SSet.const g_s) := by
    have hv1 : ((IntervalCorrespondence.intervalEdge g_s ≫ P.square).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1) = (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_s := by
      have h := congrArg SSet.yonedaEquiv (show (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
            (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ IntervalCorrespondence.intervalEdge g_s ≫ P.square =
          SSet.const ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_s) by
        rw [← Category.assoc, ← stdSimplex.δ_zero_eq_const, SlicePullback.δ_zero_intervalEdge,
          Category.assoc, P.square_one, SSet.const_comp])
      rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    rw [hδ₀, arrowEdgeRightDiagram_eval, hv1, overcategoryJoinDiagram_const_eq]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
  have hd_20 : (arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (sphereRightConeVertex m) = S := by
    have h1 : (SSet.const (sphereRightConeVertex m) : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
        (arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0) = SSet.const S := by
      rw [hEnd_d2_0, const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hd_21 : (arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (sphereRightConeVertex m) = S := by
    have h1 : (SSet.const (sphereRightConeVertex m) : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
        (arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1) = SSet.const S := by
      rw [hEnd_d2_1, const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hd_00 : (arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (sphereRightConeVertex m) = S := by
    have h1 : (SSet.const (sphereRightConeVertex m) : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
        (arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0) = SSet.const S := by
      rw [hEnd_d0_0, const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hd_01 : (arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (sphereRightConeVertex m) = Y := by
    have h1 : (SSet.const (sphereRightConeVertex m) : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
        (arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1) = SSet.const Y := by
      rw [hEnd_d0_1, const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  refine (P.eq_factorOverEdge (f := e) (u := D_f.cotensorApex) (v := D_g.cotensorApex)
    (cotensorOverEdge hX m s) (χ := f₀) ?_).symm
  change homotopyCategoryMap F f₀ ≫ g₀ = cotensorOverEdge hX m s
  have hR₁ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 1) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)) := by
    rw [← hδ₁]; exact hRface 1
  have hCotensor := cotensorOverEdge_eq_of_cone hX m s hR₁
    (hRfaces 1).1 (hRfaces 1).2.1 (hRfaces 1).2.2
  refine Eq.trans (b := cotensorOverEdgeOfCone hX m s hR₁ (hRfaces 1).2.1 (hRfaces 1).2.2)
    ?_ hCotensor.symm
  have hEnd_d1_0 : arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const f_s) := by
    rw [hδ₁]; exact (arrowEdgeRightDiagram_gerbe_eval s).1
  have hEnd_d1_1 : arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const Y) (SSet.const g_s) := by
    rw [hδ₁]; exact (arrowEdgeRightDiagram_gerbe_eval s).2
  have hR0eq : (R ≫ triangleFace X 2) ≫ arrowEndpoint X 0 = (R ≫ triangleFace X 1) ≫ arrowEndpoint X 0 := by
    rw [Category.assoc, Category.assoc,
      triangleFace_comp_arrowEndpoint_eq X 2 0 0 (by decide),
      triangleFace_comp_arrowEndpoint_eq X 1 0 0 (by decide)]
  have hR1eq : (R ≫ triangleFace X 2) ≫ arrowEndpoint X 1 = (R ≫ triangleFace X 0) ≫ arrowEndpoint X 0 := by
    rw [Category.assoc, Category.assoc,
      triangleFace_comp_arrowEndpoint_eq X 2 1 1 (by decide),
      triangleFace_comp_arrowEndpoint_eq X 0 0 1 (by decide)]
  have hR2eq : (R ≫ triangleFace X 0) ≫ arrowEndpoint X 1 = (R ≫ triangleFace X 1) ≫ arrowEndpoint X 1 := by
    rw [Category.assoc, Category.assoc,
      triangleFace_comp_arrowEndpoint_eq X 0 1 2 (by decide),
      triangleFace_comp_arrowEndpoint_eq X 1 1 2 (by decide)]
  have hComp_01_src : ArrowsOver.ofSource (Edge.id S) ≫ ArrowsOverTriangle.ofEdge₀₁ α_e ≫ p_tri =
      ArrowsOver.ofSource e := by
    rw [← Category.assoc, ArrowsOverTriangle.ofSource_comp_ofEdge₀₁, hp_tri_v0]
  have hComp_01_tgt : ArrowsOver.ofTarget (Edge.id S) ≫ ArrowsOverTriangle.ofEdge₀₁ α_e ≫ p_tri =
      ArrowsOver.ofSource e := by
    rw [← Category.assoc, ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁, hp_tri_v1]
  let d₂₀ := arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0
  let d₂₁ := arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1
  let d₀₀ := arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0
  let d₀₁ := arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1
  let d₁₀ := arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
    arrowEndpoint X 0
  let d₁₁ := arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
    arrowEndpoint X 1
  have hr₂₀ : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 2) ≫ arrowEndpoint X 0) = d₂₀ := by
    rw [← Category.assoc, hRface 2]
  have hr₂₁ : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 2) ≫ arrowEndpoint X 1) = d₂₁ := by
    rw [← Category.assoc, hRface 2]
  have hr₀₀ : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 0) ≫ arrowEndpoint X 0) = d₀₀ := by
    rw [← Category.assoc, hRface 0]
  have hr₀₁ : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 0) ≫ arrowEndpoint X 1) = d₀₁ := by
    rw [← Category.assoc, hRface 0]
  have hr₁₀ : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 1) ≫ arrowEndpoint X 0) = d₁₀ := by
    rw [← Category.assoc, hR₁]
  have hr₁₁ : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 1) ≫ arrowEndpoint X 1) = d₁₁ := by
    rw [← Category.assoc, hR₁]
  let hd₁₀ := arrowEdgeRightDiagram_gerbe_vertex_zero s
  let hd₁₁ := arrowEdgeRightDiagram_gerbe_vertex_one s
  have ht₂ : (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm (Edge.id S).edge := by
    rw [Category.assoc, hσ_tgt, ArrowsOverTriangle.δ₂_comp_simplex α_e]
  have ht₀ : (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc, hσ_tgt, ArrowsOverTriangle.δ₀_comp_simplex α_e]
  have ht₁ : (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc]
    exact SSet.yonedaEquiv_symm_comp s.edge (unbandedGerbesTarget X (m + 2))
  let u₂ := homMk (rightConeOverEdgeOfCone ht₂ (hRface 2) hd_20 hd_21)
  let u₀ := homMk (rightConeOverEdgeOfCone ht₀ (hRface 0) hd_00 hd_01)
  let u₁ := homMk (rightConeOverEdgeOfCone ht₁ hR₁ hd₁₀ hd₁₁)
  let G := ArrowsOver.ofTarget e
  let J := ArrowsOverTriangle.ofEdge₀₁ α_e ≫ p_tri
  have hap {A B D : SSet.{u + 1}} {K : A ⟶ B} {L : B ⟶ D} {M : A ⟶ D}
      (h : K ≫ L = M) (v : A _⦋0⦌) :
      L.app (op ⦋0⦌) (K.app (op ⦋0⦌) v) = M.app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v
  let u₂' := eqToHom (congrArg HomotopyCategory.mk (hap hComp_01_src
      (rightConeSliceVertex hd_20 hr₂₀)).symm) ≫
    homotopyCategoryMap J u₂ ≫
    eqToHom (congrArg HomotopyCategory.mk (hap hComp_01_tgt (rightConeSliceVertex hd_21 hr₂₁)))
  let cast {A B : SSet.{u + 1}} (K : A ⟶ B) {a b : A _⦋0⦌} (h : a = b) :=
    castVertex K h
  let hv₀ := rightConeSliceVertex_eq (hEnd_d2_0.trans (arrowEdgeRightDiagram_gerbe_eval s).1.symm)
    hd_20 hd₁₀ hr₂₀ hr₁₀ hR0eq
  let hv₁ := rightConeSliceVertex_eq (hEnd_d2_1.trans hEnd_d0_0.symm)
    hd_21 hd_00 hr₂₁ hr₀₀ hR1eq
  let hv₂ := rightConeSliceVertex_eq (hEnd_d0_1.trans (arrowEdgeRightDiagram_gerbe_eval s).2.symm)
    hd_01 hd₁₁ hr₀₁ hr₁₁ hR2eq
  have hComp_e : u₂' ≫ cast F hv₁ ≫ u₀ =
      cast F hv₀ ≫ u₁ ≫ cast G hv₂.symm := by
    exact projected_rightConeOverEdgeOfCone_comp α_e σ hσ_tgt p_tri
      hp_tri_v0 hp_tri_v1 hp_tri_v2 hp_tri_d0 hp_tri_d1 R hR hδ₁ ht₂ ht₀ ht₁
      (hRface 2) (hRface 0) hR₁ hd_20 hd_21 hd_00 hd_01 hd₁₀ hd₁₁
      hComp_01_src hComp_01_tgt hv₀ hv₁ hv₂

  let hApex_g' := projection_cotensorEvaluation_eq_limitConeApex D_g.q D_g.hq (boundaryLastVertex (m + 2))
  let i₂₀ := rightConeComparisonFromSlice (m := m) D_f.hq D_f.hlim hd_20 hEnd_d2_0 hr₂₀ (hRfaces 2).2.1 hApex_f.symm
  let i₂₁ := rightConeComparisonFromSlice (m := m) hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) hd_21 hEnd_d2_1
    hr₂₁ (hRfaces 2).2.2 hApex_g.symm
  let i₀₀ := rightConeComparisonFromSlice (m := m) hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) hd_00 hEnd_d0_0
    hr₀₀ (hRfaces 0).2.1 hApex_g.symm
  let i₀₁ := rightConeComparisonFromSlice (m := m) D_g.hq D_g.hlim hd_01 hEnd_d0_1 hr₀₁ (hRfaces 0).2.2 hApex_g'.symm
  let i₁₀ := rightConeComparisonFromSlice (m := m) D_f.hq D_f.hlim hd₁₀ (arrowEdgeRightDiagram_gerbe_eval s).1
    hr₁₀ (hRfaces 1).2.1 hApex_f.symm
  let i₁₁ := rightConeComparisonFromSlice (m := m) D_g.hq D_g.hlim hd₁₁ (arrowEdgeRightDiagram_gerbe_eval s).2
    hr₁₁ (hRfaces 1).2.2 hApex_g'.symm
  let j₂₀ := rightConeComparisonFromSlice (m := m) (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀
    hd_20 hEnd_d2_0 hr₂₀ (hRfaces 2).2.1 rfl
  let j₂₁ := rightConeComparisonFromSlice (m := m) (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
    hd_21 hEnd_d2_1 hr₂₁ (hRfaces 2).2.2 rfl
  have hP : homMk (P.overEdge D_g.cotensorApex) ≫ homotopyCategoryMap G i₀₁.hom =
      homotopyCategoryMap F i₀₀.hom ≫ u₀ :=
    rightConeOverEdgeOfCone_pullback_face P D_g.hq D_g.hlim hApex_g'.symm hδ₀ ht₀ (hRface 0)
      (hRfaces 0).1 (hRfaces 0).2.1 (hRfaces 0).2.2 hd_00 hd_01 hEnd_d0_0 hEnd_d0_1
  have hJArrow : J ≫ ArrowsOver.toArrow e = ArrowsOver.toArrow (Edge.id S) := by
    dsimp only [J]
    rw [Category.assoc, hp_tri_arrow, ArrowsOverTriangle.ofEdge₀₁_toArrow]
  have hJInterval : J ≫ ArrowsOver.toInterval e = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [J]
    rw [Category.assoc, hp_tri_interval, ← Category.assoc,
      ArrowsOverTriangle.ofEdge₀₁_toTriangle, Category.assoc, hτInt_d2, SSet.comp_const]
  have hQ : homotopyCategoryMap F (homMk (sphereCotensorApexEdge Q_ι)) ≫ homotopyCategoryMap F j₂₁.hom =
      homotopyCategoryMap F j₂₀.hom ≫ u₂' :=
    rightConeOverEdgeOfCone_slice_face e_ι hQ_ι hQ_ι_lim₀ hQ_ι_lim₁ hδ₂ ht₂ (hRface 2)
      (hRfaces 2).1 (hRfaces 2).2.1 (hRfaces 2).2.2 hd_20 hd_21 hEnd_d2_0 hEnd_d2_1
      J hJArrow hJInterval hComp_01_src hComp_01_tgt
  have hMatch₀ : i₂₀.hom ≫ eqToHom (congrArg HomotopyCategory.mk hv₀) = i₁₀.hom :=
    (rightConeComparisonFromSlice_match D_f.hq D_f.hlim hd_20 hd₁₀ hEnd_d2_0
      (arrowEdgeRightDiagram_gerbe_eval s).1 hr₂₀ (hRfaces 2).2.1 hr₁₀ (hRfaces 1).2.1
      hR0eq hApex_f.symm).1
  have hMatch₁ : i₂₁.inv ≫ i₀₀.hom = eqToHom (congrArg HomotopyCategory.mk hv₁) :=
    (rightConeComparisonFromSlice_match hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) hd_21 hd_00
      hEnd_d2_1 hEnd_d0_0 hr₂₁ (hRfaces 2).2.2 hr₀₀ (hRfaces 0).2.1 hR1eq hApex_g.symm).2.1
  have hMatch₂ : eqToHom (congrArg HomotopyCategory.mk hv₂.symm) ≫ i₀₁.inv = i₁₁.inv :=
    (rightConeComparisonFromSlice_match D_g.hq D_g.hlim hd_01 hd₁₁ hEnd_d0_1
      (arrowEdgeRightDiagram_gerbe_eval s).2 hr₀₁ (hRfaces 0).2.2 hr₁₁ (hRfaces 1).2.2
      hR2eq hApex_g'.symm).2.2
  have hCoerce₀ : eqToHom (congrArg HomotopyCategory.mk hApex_f) ≫
      (limitConeApexIso D_f.hq D_f.hlim (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀).hom ≫
      j₂₀.hom = i₂₀.hom := by
    have h := limitConeApexIso_comp_rightConeComparisonFromSlice D_f.hq D_f.hlim
      (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀ hd_20 hEnd_d2_0 hr₂₀ (hRfaces 2).2.1
      hApex_f.symm rfl
    simpa only [eqToHom_refl, Category.id_comp] using h
  have hCoerce₁ :
      (limitConeApexIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
        hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hApex_g.symm) ≫ i₂₁.hom = j₂₁.hom := by
    have h := limitConeApexIso_comp_rightConeComparisonFromSlice
      (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁ hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)
      hd_21 hEnd_d2_1 hr₂₁ (hRfaces 2).2.2 rfl hApex_g.symm
    simpa only [eqToHom_refl, Category.id_comp] using h
  have hNormalized :
      homotopyCategoryMap F (c₀ ≫ c₁ ≫ w ≫ b) ≫ homotopyCategoryMap F i₂₁.hom =
        homotopyCategoryMap F i₂₀.hom ≫ u₂' := by
    have hb : b ≫ i₂₁.hom = j₂₁.hom :=
      (Category.assoc _ _ _).trans hCoerce₁
    have ha : (c₀ ≫ c₁) ≫ j₂₀.hom = i₂₀.hom :=
      (Category.assoc _ _ _).trans hCoerce₀
    exact (congrArg (fun v ↦ homotopyCategoryMap F v ≫ homotopyCategoryMap F i₂₁.hom)
      (Category.assoc c₀ c₁ (w ≫ b)).symm).trans
      (map_comp_face_comparison (SSet.mapHomotopyCategory F)
        (c₀ ≫ c₁) w b j₂₀.hom j₂₁.hom i₂₀.hom i₂₁.hom u₂' ha hb hQ)
  have hCast {A B : SSet.{u + 1}} (K : A ⟶ B) {x y : A _⦋0⦌} (h : x = y) :
      homotopyCategoryMap K (eqToHom (congrArg HomotopyCategory.mk h)) = cast K h :=
    eqToHom_map (SSet.mapHomotopyCategory K) (congrArg HomotopyCategory.mk h)
  have hHead : homotopyCategoryMap F i₂₀.hom ≫ cast F hv₀ = homotopyCategoryMap F i₁₀.hom := by
    exact (congrArg (homotopyCategoryMap F i₂₀.hom ≫ ·) (hCast F hv₀).symm).trans
      (((homotopyCategoryMap_comp F _ _).symm).trans
        (congrArg (homotopyCategoryMap F) hMatch₀))
  have hMid : homotopyCategoryMap F i₂₁.inv ≫ homotopyCategoryMap F i₀₀.hom = cast F hv₁ := by
    exact ((homotopyCategoryMap_comp F _ _).symm).trans
      ((congrArg (homotopyCategoryMap F) hMatch₁).trans (hCast F hv₁))
  have hTail : cast G hv₂.symm ≫ homotopyCategoryMap G i₀₁.inv = homotopyCategoryMap G i₁₁.inv := by
    exact (congrArg (· ≫ homotopyCategoryMap G i₀₁.inv) (hCast G hv₂.symm).symm).trans
      (((homotopyCategoryMap_comp G _ _).symm).trans
        (congrArg (homotopyCategoryMap G) hMatch₂))
  have hCone : cotensorOverEdgeOfCone hX m s hR₁ (hRfaces 1).2.1 (hRfaces 1).2.2 =
      homotopyCategoryMap F i₁₀.hom ≫ u₁ ≫ homotopyCategoryMap G i₁₁.inv := by
    dsimp only [cotensorOverEdgeOfCone, i₁₀, i₁₁, rightConeComparisonFromSlice, Iso.trans_hom, Iso.trans_inv,
      eqToIso.hom, eqToIso.inv]
    rfl
  let objF (z : (sliceAt X S) _⦋0⦌) := HomotopyCategory.mk (F.app (op ⦋0⦌) z)
  let objG (z : (sliceAt X Y) _⦋0⦌) := HomotopyCategory.mk (G.app (op ⦋0⦌) z)
  have hGlued : homotopyCategoryMap F f₀ ≫ g₀ =
      homotopyCategoryMap F i₁₀.hom ≫ u₁ ≫ homotopyCategoryMap G i₁₁.inv :=
    comp_of_face_comparisons (C := (ArrowsOver e).HomotopyCategory)
      (a := objF D_f.cotensorApex)
      (b := objF (P.functor.app (op ⦋0⦌) D_g.cotensorApex))
      (c := objG D_g.cotensorApex)
      (d₀ := objF (rightConeSliceVertex hd_20 hr₂₀))
      (d₁ := objF (rightConeSliceVertex hd_21 hr₂₁))
      (d₂ := objF (rightConeSliceVertex hd_00 hr₀₀))
      (d₃ := objG (rightConeSliceVertex hd_01 hr₀₁))
      (d₄ := objF (rightConeSliceVertex hd₁₀ hr₁₀))
      (d₅ := objG (rightConeSliceVertex hd₁₁ hr₁₁))
      (homotopyCategoryMap F f₀) g₀ (homotopyCategoryMap F i₂₀.hom)
      (BandedGerbeCompatibility.homotopyCategoryMapIso F i₂₁) (homotopyCategoryMap F i₀₀.hom)
      (BandedGerbeCompatibility.homotopyCategoryMapIso G i₀₁) (homotopyCategoryMap F i₁₀.hom)
      (homotopyCategoryMap G i₁₁.inv) u₀ u₁ u₂' (cast F hv₀) (cast F hv₁) (cast G hv₂.symm)
      hNormalized hP hHead hMid hTail hComp_e
  exact Eq.trans (b := homotopyCategoryMap F i₁₀.hom ≫ u₁ ≫ homotopyCategoryMap G i₁₁.inv)
    hGlued hCone.symm


set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Key factorization equation (`cotensorOverEdge_factorOverEdge`):**
For any edge `s : Edge f_u g_u` of `Gerb_{m+2}(X)` over `e : Edge S Y`, any slice pullback `P`
along `e`, and any pointwise sphere-cotensor arrow cone `Q_ι` in `X_{/S}` over the slice isomorphism
`e_ι = gerbeEdgeSliceMap s P : f_s ⟶ P.functor g_s`, `P.factorOverEdge (cotensorOverEdge hX m s)`
is identified in `h(X_{/S})` with `homMk (sphereCotensorApexEdge Q_ι)` conjugated by the canonical
`limitConeApexIso`s! -/
private theorem cotensorOverEdge_factorOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge))
    {Q_ι : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))}
    (hQ_ι : simplicialJoinInr _ _ ≫ Q_ι =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge (gerbeEdgeSliceEdge s P)))
    (hQ_ι_lim : IsLimitDiagram Q_ι)
    (hQ_ι_lim₀ : IsLimitDiagram (Q_ι ≫ arrowEndpoint _ 0))
    (hQ_ι_lim₁ : IsLimitDiagram (Q_ι ≫ arrowEndpoint _ 1)) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u
    let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    let D_f := gerbeBandDescentData hX m f_u
    let D_g := gerbeBandDescentData hX m g_u
    have hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) =
        SSet.const (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) := by
      rw [← Category.assoc, D_g.hq, SSet.const_comp]
    have hApex_f : D_f.cotensorApex =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ D_f.q) :=
      projection_cotensorEvaluation_eq_limitConeApex D_f.q D_f.hq (boundaryLastVertex (m + 2))
    have hApex_g : P.functor.app (op ⦋0⦌) D_g.cotensorApex =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (D_g.q ≫ P.functor)) := by
      dsimp only [D_g, GerbeBandDescentData.cotensorApex]
      rw [projection_cotensorEvaluation_eq_limitConeApex D_g.q D_g.hq (boundaryLastVertex (m + 2))]
      dsimp only [limitConeApex]
      exact (SSet.yonedaEquiv_comp _ P.functor).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    P.factorOverEdge (cotensorOverEdge hX m s) =
      eqToHom (congrArg HomotopyCategory.mk hApex_f) ≫
        (limitConeApexIso D_f.hq D_f.hlim (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀).hom ≫
        homMk (sphereCotensorApexEdge Q_ι) ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
          hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hApex_g.symm) := by
  intro S Y _ _ D_f D_g hq_gP hApex_f hApex_g
  let e := s.map (unbandedGerbesTarget X (m + 2))
  let e_ι := gerbeEdgeSliceEdge s P
  let f_s := unbandedGerbeSliceVertex f_u
  let g_s := unbandedGerbeSliceVertex g_u
  have hcomp_gerbe : homMk (e_ι.map (ArrowsOver.ofSource e)) ≫ homMk (P.overEdge g_s) =
      homMk (gerbeEdgeToArrowsOver s) := by
    rw [← homotopyCategoryMap_homMk, gerbeEdgeSliceEdge_homMk, gerbeEdgeSliceMap, P.factorOverEdge_spec]
  obtain ⟨τ₀⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp_gerbe
  let τMap : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOver e := SSet.yonedaEquiv.symm τ₀.simplex
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := τMap ≫ ArrowsOver.toArrow e
  let τInt : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1] := τMap ≫ ArrowsOver.toInterval e
  have hτInt_d2 : stdSimplex.δ (2 : Fin 3) ≫ τInt = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [τInt, τMap]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ₀.d₂, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc, ArrowsOver.ofSource_toInterval, SSet.comp_const]
  have hτInt_d0 : stdSimplex.δ (0 : Fin 3) ≫ τInt = 𝟙 Δ[1] := by
    dsimp only [τInt, τMap]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ₀.d₀, P.yonedaEquiv_symm_overEdge,
      Category.assoc, SlicePullback.overMap, pullback.lift_snd, IntervalCorrespondence.intervalEdge,
      lift_snd]
  have hτInt_d1 : stdSimplex.δ (1 : Fin 3) ≫ τInt = 𝟙 Δ[1] := by
    dsimp only [τInt, τMap]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ₀.d₁]
    dsimp only [gerbeEdgeToArrowsOver]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
    rw [Equiv.symm_apply_apply, pullback.lift_snd]
  let α_e : Edge.CompStruct (Edge.id S) e e :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (τInt ≫ SSet.yonedaEquiv.symm e.edge))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
          hτInt_d2, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _), Category.assoc,
          ← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, Edge.id_edge]
        have h2 : (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X) = stdSimplex.σ (0 : Fin 1) ≫ SSet.const S :=
          (SSet.comp_const _ _).symm
        rw [h2, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const])
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
          hτInt_d0, Category.id_comp])
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
          hτInt_d1, Category.id_comp])
  have hα_simp : SSet.yonedaEquiv.symm α_e.simplex = τInt ≫ SSet.yonedaEquiv.symm e.edge :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  have hσ_tgt : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm α_e.simplex := by
    rw [hα_simp]
    dsimp only [σ, τInt]
    rw [Category.assoc, pullback.condition, Category.assoc]
  -- Projection `p_tri : ArrowsOverTriangle α_e ⟶ ArrowsOver e` sending `map₀₁` to `ofSource e` and `map₁₂`/`map₀₂` to `id`.
  let p_tri : ArrowsOverTriangle α_e ⟶ ArrowsOver e :=
    pullback.lift (ArrowsOverTriangle.toArrow α_e) (ArrowsOverTriangle.toTriangle α_e ≫ τInt)
      (by
        rw [Category.assoc, ← hα_simp]
        exact pullback.condition)
  have hp_tri_d0 : ArrowsOverTriangle.ofEdge₁₂ α_e ≫ p_tri = 𝟙 (ArrowsOver e) := by
    apply pullback.hom_ext
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_fst, ArrowsOverTriangle.ofEdge₁₂_toArrow, Category.id_comp]
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        ArrowsOverTriangle.ofEdge₁₂_toTriangle, Category.assoc, hτInt_d0, Category.comp_id,
        Category.id_comp]
  have hp_tri_d1 : ArrowsOverTriangle.ofEdge₀₂ α_e ≫ p_tri = 𝟙 (ArrowsOver e) := by
    apply pullback.hom_ext
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_fst, ArrowsOverTriangle.ofEdge₀₂_toArrow, Category.id_comp]
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        ArrowsOverTriangle.ofEdge₀₂_toTriangle, Category.assoc, hτInt_d1, Category.comp_id,
        Category.id_comp]
  have hp_tri_v0 : ArrowsOverTriangle.ofVertex₀ α_e ≫ p_tri = ArrowsOver.ofSource e := by
    apply pullback.hom_ext
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_fst, ArrowsOverTriangle.ofVertex₀_toArrow,
        ArrowsOver.ofSource_toArrow]
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        ArrowsOverTriangle.ofVertex₀_toTriangle, ArrowsOver.ofSource_toInterval]
      have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) :
          (sliceAt X S) ⟶ Δ[2]) ≫ τInt = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        have hfac : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (sliceAt X S) ⟶ Δ[2]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ stdSimplex.δ (2 : Fin 3) := by
          rw [SSet.const_comp]; rfl
        rw [hfac, Category.assoc, hτInt_d2, SSet.comp_const]
      exact h0
  have hp_tri_v1 : ArrowsOverTriangle.ofVertex₁ α_e ≫ p_tri = ArrowsOver.ofSource e := by
    apply pullback.hom_ext
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_fst, ArrowsOverTriangle.ofVertex₁_toArrow,
        ArrowsOver.ofSource_toArrow]
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        ArrowsOverTriangle.ofVertex₁, pullback.lift_snd, ArrowsOver.ofSource_toInterval]
      have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) :
          (sliceAt X S) ⟶ Δ[2]) ≫ τInt = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        have hfac : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (sliceAt X S) ⟶ Δ[2]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (2 : Fin 3) := by
          rw [SSet.const_comp]; rfl
        rw [hfac, Category.assoc, hτInt_d2, SSet.comp_const]
      exact h1
  have hp_tri_v2 : ArrowsOverTriangle.ofVertex₂ α_e ≫ p_tri = ArrowsOver.ofTarget e := by
    apply pullback.hom_ext
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_fst, ArrowsOverTriangle.ofVertex₂_toArrow,
        ArrowsOver.ofTarget_toArrow]
    · dsimp only [p_tri]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        ArrowsOverTriangle.ofVertex₂, pullback.lift_snd, ArrowsOver.ofTarget_toInterval]
      have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) :
          (sliceAt X Y) ⟶ Δ[2]) ≫ τInt = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        have hfac : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (sliceAt X Y) ⟶ Δ[2]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 3) := by
          rw [SSet.const_comp]; rfl
        rw [hfac, Category.assoc, hτInt_d0, Category.comp_id]
      exact h2
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm e_ι.edge ≫ overcategoryArrow (SSet.const S) := by
    dsimp only [σ, τMap]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ₀.d₂, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc, ArrowsOver.ofSource_toArrow]
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = IntervalCorrespondence.intervalEdge g_s ≫ P.square := by
    dsimp only [σ, τMap]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ₀.d₀, P.yonedaEquiv_symm_overEdge,
      Category.assoc, SlicePullback.overMap, pullback.lift_fst]
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2) := by
    dsimp only [σ, τMap]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, τ₀.d₁]
    dsimp only [gerbeEdgeToArrowsOver]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
    rw [Equiv.symm_apply_apply, pullback.lift_fst]
  have hp_tri_arrow : p_tri ≫ ArrowsOver.toArrow e = ArrowsOverTriangle.toArrow α_e :=
    pullback.lift_fst _ _ _
  have hp_tri_interval : p_tri ≫ ArrowsOver.toInterval e =
      ArrowsOverTriangle.toTriangle α_e ≫ τInt :=
    pullback.lift_snd _ _ _
  exact cotensorOverEdge_factor_from_triangle hX m s P hQ_ι hQ_ι_lim hQ_ι_lim₀ hQ_ι_lim₁
    τInt σ α_e hσ_tgt p_tri hp_tri_arrow hp_tri_interval hτInt_d2 hp_tri_d0 hp_tri_d1
    hp_tri_v0 hp_tri_v1 hp_tri_v2 hδ₂ hδ₀ hδ₁

end

end HigherToposTheory.RelativeBandFunctor
