module

import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
public import HigherToposTheory.Chapter7.GerbeCohomologyClassification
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
public import HigherToposTheory.Chapter7.ArrowsOverEdge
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
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent

/-! # Coherence of relative sphere cotensors

Functoriality of the total cotensor and its discrete truncation along coherent squares.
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

private theorem finite_rightCone_local (K : SSet.{u}) [K.Finite] :
    (simplicialJoin K (Δ[0] : SSet.{u})).Finite where
  finite := Finite.of_injective _
    (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding K
      (Δ[0] : SSet.{u})).injective

private theorem yonedaEquiv_stdSimplex_map {n m : SimplexCategory} (f : n ⟶ m) :
    SSet.yonedaEquiv (stdSimplex.map f) = stdSimplex.objEquiv.symm f := by
  apply stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext k; rfl

/-- Faithfulness of `discreteArrowCartIncl X : O^(2)_X ⟶ Fun(Δ¹, X)` on homotopy categories. -/
private theorem yonedaEquiv_δ_comp_δ (i : Fin 2) (j : Fin 3) (v : Fin 3)
    (hv : (SimplexCategory.δ j).toOrderHom ((SimplexCategory.δ i).toOrderHom 0) = v) :
    SSet.yonedaEquiv ((stdSimplex.δ i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ stdSimplex.δ j) =
      stdSimplex.obj₀Equiv.symm v := by
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ i) ≫
    stdSimplex.map (SimplexCategory.δ j)) = _
  rw [← CategoryTheory.Functor.map_comp, yonedaEquiv_stdSimplex_map]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  exact hv

private theorem mem_truncatedArrowPullbackSubcategory_of_compStruct {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {u v : (discreteArrowCart X) _⦋0⦌} {s₁ s₂ : Edge u v}
    (σ : Edge.CompStruct (Edge.id ((discreteArrowCartIncl X).app (op ⦋0⦌) u))
      (s₁.map (discreteArrowCartIncl X)) (s₂.map (discreteArrowCartIncl X)))
    (hσ0 : (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (discreteArrowCartIncl X).app (op ⦋0⦌) u)
    (hσ1 : (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (discreteArrowCartIncl X).app (op ⦋0⦌) u)
    (hσ2 : (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) =
      (discreteArrowCartIncl X).app (op ⦋0⦌) v)
    (hmem_full : σ.simplex ∈ (truncatedArrowFullSubcategory X 2).obj (op ⦋2⦌)) :
    (⟨σ.simplex, hmem_full⟩ : (truncatedArrowFullSubcategory X 2 : SSet.{u + 1}) _⦋2⦌) ∈
      (truncatedArrowPullbackSubcategory X 2).obj (op ⦋2⦌) := by
  let σFull : (truncatedArrowFullSubcategory X 2 : SSet.{u + 1}) _⦋2⦌ := ⟨σ.simplex, hmem_full⟩
  have hPB : ∀ p : (Λ[2, 2] : SSet.{u + 1}) ⟶ X, ∃ c, IsInfinityLimit p c := fun p ↦ by
    obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
    exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩
  rw [mem_truncatedArrowPullbackSubcategory_iff 2 hPB σFull]
  intro a
  let f : ⦋1⦌ ⟶ ⦋2⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv a)
  have ha : a = stdSimplex.map f := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map]
    exact (stdSimplex.objEquiv.symm_apply_apply _).symm
  rw [ha]
  have hEdgePB (s : Edge u v) :
      IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm s.edge ≫ discreteArrowCartIncl X)) := by
    have h := ((mem_truncatedArrowPullbackSubcategory_iff 2 hPB s.edge.val).1 s.edge.property) (𝟙 Δ[1])
    rw [Category.id_comp] at h
    have heq : SSet.yonedaEquiv.symm s.edge ≫ discreteArrowCartIncl X =
        SSet.yonedaEquiv.symm s.edge.val ≫ (truncatedArrowFullSubcategory X 2).ι := by
      rw [discreteArrowCartIncl, ← Category.assoc, SSet.yonedaEquiv_symm_comp]; rfl
    rwa [heq]
  have hConstPB (w : (discreteArrowCart X) _⦋0⦌) :
      IsLimitDiagram (arrowCoherentSquare
        (SSet.yonedaEquiv.symm (Edge.id ((discreteArrowCartIncl X).app (op ⦋0⦌) w)).edge)) := by
    have h := ((mem_truncatedArrowPullbackSubcategory_iff 2 hPB (Edge.id w).edge.val).1
      (Edge.id w).edge.property) (𝟙 Δ[1])
    rw [Category.id_comp] at h
    have heq : SSet.yonedaEquiv.symm (Edge.id ((discreteArrowCartIncl X).app (op ⦋0⦌) w)).edge =
        SSet.yonedaEquiv.symm (Edge.id w).edge.val ≫ (truncatedArrowFullSubcategory X 2).ι := by
      rw [← Edge.map_id, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, discreteArrowCartIncl,
        ← Category.assoc, SSet.yonedaEquiv_symm_comp]; rfl
    rwa [heq]
  have hComp_eq : stdSimplex.map f ≫ SSet.yonedaEquiv.symm σFull ≫ (truncatedArrowFullSubcategory X 2).ι =
      stdSimplex.map f ≫ SSet.yonedaEquiv.symm σ.simplex := by
    rw [SSet.yonedaEquiv_symm_comp]; rfl
  rw [hComp_eq]
  have hIdEdge (x : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) :
      SSet.yonedaEquiv.symm (Edge.id x).edge = (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge]
    have h2 : (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ _) =
        stdSimplex.σ (0 : Fin 1) ≫ SSet.const x := (SSet.comp_const _ _).symm
    rw [h2, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hle : (f.toOrderHom 0).val ≤ (f.toOrderHom 1).val := f.toOrderHom.monotone (by decide)
  by_cases heq01 : f.toOrderHom 0 = f.toOrderHom 1
  · have hf_const : f = SimplexCategory.const ⦋1⦌ ⦋2⦌ (f.toOrderHom 0) := by
      ext i; fin_cases i
      · rfl
      · exact congrArg Fin.val heq01.symm
    rw [hf_const]
    have hfac : stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ (f.toOrderHom 0)) ≫
        SSet.yonedaEquiv.symm σ.simplex =
        SSet.const ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm (f.toOrderHom 0))) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      rfl
    rw [hfac, ← hIdEdge]
    generalize f.toOrderHom 0 = j
    fin_cases j
    · change IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm (Edge.id
        ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge))
      rw [hσ0]; exact hConstPB u
    · change IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm (Edge.id
        ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).edge))
      rw [hσ1]; exact hConstPB u
    · change IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm (Edge.id
        ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2))).edge))
      rw [hσ2]; exact hConstPB v
  · have hlt : (f.toOrderHom 0).val < (f.toOrderHom 1).val :=
      lt_of_le_of_ne hle (fun h ↦ heq01 (Fin.ext h))
    have h0 : (f.toOrderHom 0).val < 3 := (f.toOrderHom 0).isLt
    have h1 : (f.toOrderHom 1).val < 3 := (f.toOrderHom 1).isLt
    have hcases : f = SimplexCategory.δ (2 : Fin 3) ∨
        f = SimplexCategory.δ (1 : Fin 3) ∨ f = SimplexCategory.δ (0 : Fin 3) := by
      by_cases h00 : (f.toOrderHom 0).val = 0
      · by_cases h11 : (f.toOrderHom 1).val = 1
        · left; ext i; fin_cases i
          · simpa [SimplexCategory.δ, Fin.succAbove] using h00
          · simpa [SimplexCategory.δ, Fin.succAbove] using h11
        · right; left; ext i; fin_cases i
          · simpa [SimplexCategory.δ, Fin.succAbove] using h00
          · have h12 : (f.toOrderHom 1).val = 2 := by omega
            simpa [SimplexCategory.δ, Fin.succAbove] using h12
      · right; right; ext i; fin_cases i
        · have h01 : (f.toOrderHom 0).val = 1 := by omega
          simpa [SimplexCategory.δ, Fin.succAbove] using h01
        · have h12 : (f.toOrderHom 1).val = 2 := by omega
          simpa [SimplexCategory.δ, Fin.succAbove] using h12
    rcases hcases with h | h | h
    · rw [h]
      change IsLimitDiagram (arrowCoherentSquare (stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex))
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂]
      exact hConstPB u
    · rw [h]
      change IsLimitDiagram (arrowCoherentSquare (stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex))
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact hEdgePB s₂
    · rw [h]
      change IsLimitDiagram (arrowCoherentSquare (stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex))
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact hEdgePB s₁

private theorem homMk_eq_of_map_discreteArrowCartIncl_eq {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {u v : (discreteArrowCart X) _⦋0⦌} (s₁ s₂ : Edge u v)
    (h : homMk (s₁.map (discreteArrowCartIncl X)) = homMk (s₂.map (discreteArrowCartIncl X))) :
    homMk s₁ = homMk s₂ := by
  let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
  have hcomp : homMk (Edge.id ((discreteArrowCartIncl X).app (op ⦋0⦌) u)) ≫
      homMk (s₁.map (discreteArrowCartIncl X)) = homMk (s₂.map (discreteArrowCartIncl X)) := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, h]
  obtain ⟨σ⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  have hσv (i : Fin 2) (j : Fin 3) (k : Fin 3)
      (hk : (SimplexCategory.δ j).toOrderHom ((SimplexCategory.δ i).toOrderHom 0) = k) :
      ((ihom (Δ[1] : SSet.{u + 1})).obj X).δ i
        (((ihom (Δ[1] : SSet.{u + 1})).obj X).δ j σ.simplex) =
      (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) := by
    change SSet.yonedaEquiv (stdSimplex.δ i ≫ stdSimplex.δ j ≫ SSet.yonedaEquiv.symm σ.simplex) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_δ_comp_δ i j k hk]
  have hσ0 : (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (discreteArrowCartIncl X).app (op ⦋0⦌) u := by
    have hsrc := (Edge.id ((discreteArrowCartIncl X).app (op ⦋0⦌) u)).src_eq
    rw [← σ.d₂] at hsrc
    exact (hσv 1 2 0 (by decide)).symm.trans hsrc
  have hσ1 : (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (discreteArrowCartIncl X).app (op ⦋0⦌) u := by
    have htgt := (Edge.id ((discreteArrowCartIncl X).app (op ⦋0⦌) u)).tgt_eq
    rw [← σ.d₂] at htgt
    exact (hσv 0 2 1 (by decide)).symm.trans htgt
  have hσ2 : (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) =
      (discreteArrowCartIncl X).app (op ⦋0⦌) v := by
    have htgt := (s₁.map (discreteArrowCartIncl X)).tgt_eq
    rw [← σ.d₀] at htgt
    exact (hσv 0 0 2 (by decide)).symm.trans htgt
  have hmem_full : σ.simplex ∈ (truncatedArrowFullSubcategory X 2).obj (op ⦋2⦌) := by
    intro i
    have hV : ((ihom (Δ[1] : SSet.{u + 1})).obj X).map i.op σ.simplex =
        (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm (i.toOrderHom 0)) := by
      have hi : i = SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.toOrderHom 0) := by
        ext x; fin_cases x; rfl
      rw [hi]
      change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.toOrderHom 0)) ≫
          SSet.yonedaEquiv.symm σ.simplex) = _
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_stdSimplex_map]
      congr 1
    dsimp only [truncatedArrowFullSubcategory, fullSubcategory]
    rw [hV]
    change arrowVertexEquiv X _ ∈ truncatedArrows X 2
    generalize i.toOrderHom 0 = j
    fin_cases j
    · change arrowVertexEquiv X ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ _
      rw [hσ0]; exact (mem_fullSubcategory_obj_zero _ _).1 u.val.property
    · change arrowVertexEquiv X ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈ _
      rw [hσ1]; exact (mem_fullSubcategory_obj_zero _ _).1 u.val.property
    · change arrowVertexEquiv X ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2)) ∈ _
      rw [hσ2]; exact (mem_fullSubcategory_obj_zero _ _).1 v.val.property
  let σFull : (truncatedArrowFullSubcategory X 2 : SSet.{u + 1}) _⦋2⦌ := ⟨σ.simplex, hmem_full⟩
  have hmem_pb : σFull ∈ (truncatedArrowPullbackSubcategory X 2).obj (op ⦋2⦌) :=
    mem_truncatedArrowPullbackSubcategory_of_compStruct hX σ hσ0 hσ1 hσ2 hmem_full
  let σCart : Edge.CompStruct (Edge.id u) s₁ s₂ :=
    Edge.CompStruct.mk ⟨σFull, hmem_pb⟩
      (Subtype.ext (Subtype.ext (by exact σ.d₂)))
      (Subtype.ext (Subtype.ext (by exact σ.d₀)))
      (Subtype.ext (Subtype.ext (by exact σ.d₁)))
  have h1 := HomotopyCategory.homMk_comp_homMk σCart
  rwa [HomotopyCategory.homMk_id, Category.id_comp] at h1

/-- Lift an edge `s : Edge f_u g_u` of `Gerb_n(X)` over its target edge `e` to an edge of
`ArrowsOver e` between `unbandedGerbeSliceVertex f_u` and `unbandedGerbeSliceVertex g_u`. -/
private def gerbeEdgeToArrowsOver {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    let e : Edge ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u)
        ((unbandedGerbesTarget X n).app (op ⦋0⦌) g_u) :=
      s.map (unbandedGerbesTarget X n)
    Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) (unbandedGerbeSliceVertex f_u))
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) := by
  intro e
  let sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X n
  have hsArr : sArr ≫ arrowEndpoint X 1 = 𝟙 Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [Category.id_comp, Category.assoc]
    change SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesTarget X n = _
    exact SSet.yonedaEquiv_symm_comp s.edge (unbandedGerbesTarget X n)
  let m : (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver e := pullback.lift sArr (𝟙 Δ[1]) hsArr
  have hArrV (w : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌) :
      (overcategoryArrow (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) w))).app (op ⦋0⦌)
        (unbandedGerbeSliceVertex w) = (unbandedGerbesIncl X n).app (op ⦋0⦌) w := by
    apply (arrowVertexEquiv X).injective
    apply SSet.yonedaEquiv.injective
    change (arrowVertexEdge ((overcategoryArrow _).app (op ⦋0⦌)
        (unbandedGerbeSliceVertex w))).edge =
      (arrowVertexEdge ((unbandedGerbesIncl X n).app (op ⦋0⦌) w)).edge
    rw [arrowVertexEdge_overcategoryArrow, unbandedGerbeSliceVertex]
    exact overVertexEdgeStruct_overcategoryVertex
      (arrowVertexEdge ((unbandedGerbesIncl X n).app (op ⦋0⦌) w))
  refine Edge.mk (SSet.yonedaEquiv m) ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.src_eq,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      have hsrc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofSource_toArrow e) (op ⦋0⦌)) (unbandedGerbeSliceVertex f_u)
      exact congrArg SSet.yonedaEquiv.symm (hsrc.trans (hArrV f_u)).symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
      have hsrc : (ArrowsOver.toInterval e).app (op ⦋0⦌)
          ((ArrowsOver.ofSource e).app (op ⦋0⦌) (unbandedGerbeSliceVertex f_u)) =
          stdSimplex.obj₀Equiv.symm 0 := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofSource_toInterval e) (op ⦋0⦌))
          (unbandedGerbeSliceVertex f_u)
        exact h1.trans (const_app_zero _ _)
      change stdSimplex.δ (1 : Fin 2) = SSet.yonedaEquiv.symm _
      rw [hsrc, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_one_eq_const]
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.tgt_eq,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      have htgt := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow e) (op ⦋0⦌)) (unbandedGerbeSliceVertex g_u)
      exact congrArg SSet.yonedaEquiv.symm (htgt.trans (hArrV g_u)).symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
      have htgt : (ArrowsOver.toInterval e).app (op ⦋0⦌)
          ((ArrowsOver.ofTarget e).app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) =
          stdSimplex.obj₀Equiv.symm 1 := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofTarget_toInterval e) (op ⦋0⦌))
          (unbandedGerbeSliceVertex g_u)
        exact h1.trans (const_app_zero _ _)
      change stdSimplex.δ (0 : Fin 2) = SSet.yonedaEquiv.symm _
      rw [htgt, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const]

/-- The induced slice morphism `f_slice ⟶ P.functor g_slice` for an edge `s : Edge f_u g_u` in
`Gerb_n(X)` and a slice pullback `P` along its target edge `e`. -/
public def gerbeEdgeSliceMap {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X n)).edge)) :
    HomotopyCategory.mk (unbandedGerbeSliceVertex f_u) ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) :=
  P.factorOverEdge (homMk (gerbeEdgeToArrowsOver s))

/-- Because every edge of `Gerb_n(X)` is a pullback square, `gerbeEdgeSliceMap s P` is an
isomorphism in `h(X_{/S})`. -/
public theorem isIso_gerbeEdgeSliceMap {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    {f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X n)).edge)) :
    letI : (sliceAt X ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsIso (gerbeEdgeSliceMap s P) := by
  let S := (unbandedGerbesTarget X n).app (op ⦋0⦌) f_u
  let Y := (unbandedGerbesTarget X n).app (op ⦋0⦌) g_u
  let e : Edge S Y := s.map (unbandedGerbesTarget X n)
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  have hsCart : IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X n) := by
    have hPB : ∀ p : (Λ[2, 2] : SSet.{u + 1}) ⟶ X, ∃ c, IsInfinityLimit p c := fun p ↦ by
      obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩
    have hmem := (mem_arrowClassPullbackSubcategory_iff
      (isPullbackStableArrowClass_relativeNGerbeArrows hX n) hPB s.edge.val).1 s.edge.property
    have hlim := hmem (𝟙 Δ[1])
    rw [Category.id_comp] at hlim
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    have heq : SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X n =
        SSet.yonedaEquiv.symm s.edge.val ≫ (arrowClassFullSubcategory (relativeNGerbeArrows X n)).ι := by
      rw [unbandedGerbesIncl, ← Category.assoc, SSet.yonedaEquiv_symm_comp]; rfl
    rwa [heq]
  have hOverCart : IsCartesianEdge (ArrowsOver.toInterval e)
      (SSet.yonedaEquiv.symm (gerbeEdgeToArrowsOver s).edge) := by
    have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    have hToArr : SSet.yonedaEquiv.symm (gerbeEdgeToArrowsOver s).edge ≫ ArrowsOver.toArrow e =
        SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X n := by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ _ = _
      rw [Equiv.symm_apply_apply, pullback.lift_fst]
    rwa [hToArr]
  have hB₁ := (ArrowsOver.bijective_comp (gerbeEdgeToArrowsOver s) hOverCart
    (ArrowsOver.ofSource_app_toInterval e _ _)).comp
    (ArrowsOver.bijective_map_ofSource (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u))
      (unbandedGerbeSliceVertex f_u))
  obtain ⟨g, hg⟩ := hB₁.2 (homMk (P.overEdge (unbandedGerbeSliceVertex g_u)))
  change homotopyCategoryMap (ArrowsOver.ofSource e) g ≫ homMk (gerbeEdgeToArrowsOver s) =
    homMk (P.overEdge (unbandedGerbeSliceVertex g_u)) at hg
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply ((ArrowsOver.bijective_comp (gerbeEdgeToArrowsOver s) hOverCart
      (ArrowsOver.ofSource_app_toInterval e _ _)).comp
      (ArrowsOver.bijective_map_ofSource (unbandedGerbeSliceVertex f_u)
        (unbandedGerbeSliceVertex f_u))).1
    change homotopyCategoryMap (ArrowsOver.ofSource e) (gerbeEdgeSliceMap s P ≫ g) ≫
        homMk (gerbeEdgeToArrowsOver s) =
      homotopyCategoryMap (ArrowsOver.ofSource e) (𝟙 (HomotopyCategory.mk (unbandedGerbeSliceVertex f_u))) ≫
        homMk (gerbeEdgeToArrowsOver s)
    rw [homotopyCategoryMap_comp, Category.assoc, hg, gerbeEdgeSliceMap, P.factorOverEdge_spec,
      homotopyCategoryMap_id_law, Category.id_comp]
  · apply ((ArrowsOver.bijective_comp (P.overEdge (unbandedGerbeSliceVertex g_u))
      (P.isCartesianEdge_overEdge (unbandedGerbeSliceVertex g_u))
      (ArrowsOver.ofSource_app_toInterval e _ _)).comp
      (ArrowsOver.bijective_map_ofSource (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u))
        (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)))).1
    change homotopyCategoryMap (ArrowsOver.ofSource e) (g ≫ gerbeEdgeSliceMap s P) ≫
        homMk (P.overEdge (unbandedGerbeSliceVertex g_u)) =
      homotopyCategoryMap (ArrowsOver.ofSource e)
        (𝟙 (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)))) ≫
        homMk (P.overEdge (unbandedGerbeSliceVertex g_u))
    rw [homotopyCategoryMap_comp, Category.assoc, gerbeEdgeSliceMap, P.factorOverEdge_spec, hg,
      homotopyCategoryMap_id_law, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_edge_of_homMk_target {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : Edge x y, homMk e = f :=
  exists_edge_of_homotopyCategory_hom f

private def gerbeEdgeSliceEdge {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X n)).edge)) :
    Edge (unbandedGerbeSliceVertex f_u)
      (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) :=
  letI : (sliceAt X ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (exists_edge_of_homMk_target (gerbeEdgeSliceMap s P)).choose

private theorem gerbeEdgeSliceEdge_homMk {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X n)).edge)) :
    letI : (sliceAt X ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk (gerbeEdgeSliceEdge s P) = gerbeEdgeSliceMap s P :=
  letI : (sliceAt X ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (exists_edge_of_homMk_target (gerbeEdgeSliceMap s P)).choose_spec

private theorem isIso_gerbeEdgeSliceEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    {f_u g_u : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X n)).edge)) :
    letI : (sliceAt X ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsIso (homMk (gerbeEdgeSliceEdge s P)) := by
  let : (sliceAt X ((unbandedGerbesTarget X n).app (op ⦋0⦌) f_u)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [gerbeEdgeSliceEdge_homMk]
  exact isIso_gerbeEdgeSliceMap hX s P

/-! #### Ambient right-cone cotensor functoriality in `X` and `ArrowsOver` -/

/-- The right cone `∂Δ[m + 3] ⋆ Δ[0]` indexing the ambient limit presentation of the sphere
cotensor in a slice `X_{/S}`. -/
private abbrev sphereRightCone (m : ℕ) : SSet.{u + 1} :=
  simplicialJoin (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})

/-- Canonical projection `∂Δ[m + 3] ⋆ Δ[0] ⟶ Δ[1]` collapsing the sphere to `0` and the cone
point to `1`. -/
private def sphereRightConeProj (m : ℕ) : sphereRightCone.{u} m ⟶ (Δ[1] : SSet.{u + 1}) :=
  simplicialJoinBifunctor.map
      (stdSimplex.isTerminalObj₀.from (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫
    (simplicialJoinStdIso 0 0).hom

/-- The cone point `1` of `sphereRightCone m = ∂Δ[m + 3] ⋆ Δ[0]`. -/
private abbrev sphereRightConeVertex (m : ℕ) : (sphereRightCone.{u} m) _⦋0⦌ :=
  (simplicialJoinInr (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)

private theorem const_sphereRightConeVertex (m : ℕ) :
    (SSet.const (sphereRightConeVertex.{u} m) : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) =
      simplicialJoinInr (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact congrArg
    ((simplicialJoinInr (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))

private theorem simplicialJoinInr_zero_zero_comp_stdIso :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem arrowVertexEquiv_functionSpaceVertexEquiv {C : SSet.{u}}
    (g : (Δ[1] : SSet.{u}) ⟶ C) :
    arrowVertexEquiv C (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C g) = g := by
  have h : SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C g =
      (SSet.unitHomEquiv _) (curry' g) := by
    change SSet.yonedaEquiv ((isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀).inv ≫
      curry' g ≫ 𝟙 _) = _
    rw [Category.comp_id]
    rfl
  rw [h]
  dsimp only [arrowVertexEquiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  exact MonoidalClosed.uncurry'_curry' g

private theorem uncurry_yonedaEquiv_symm_eq_fst_comp_arrowVertexEquiv {C : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm v) =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ arrowVertexEquiv C v := by
  let e := isTerminalTensorUnit.uniqueUpToIso (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u}))
  have hv : SSet.yonedaEquiv.symm v = e.inv ≫ (SSet.unitHomEquiv _).symm v := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj C)).apply_symm_apply v).symm
  rw [hv, uncurry_natural_left]
  change ((Δ[1] : SSet.{u}) ◁ e.inv) ≫ uncurry ((SSet.unitHomEquiv _).symm v) =
    fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ (ρ_ (Δ[1] : SSet.{u})).inv ≫
      uncurry ((SSet.unitHomEquiv _).symm v)
  rw [← Category.assoc]
  apply congrArg (· ≫ uncurry ((SSet.unitHomEquiv _).symm v))
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact isTerminalTensorUnit.hom_ext _ _

private theorem arrowVertexEquiv_eq_lift_uncurry {C : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    arrowVertexEquiv C v =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry (SSet.yonedaEquiv.symm v) := by
  rw [uncurry_yonedaEquiv_symm_eq_fst_comp_arrowVertexEquiv, lift_fst_assoc, Category.id_comp]

private theorem arrowVertexEquiv_arrowVertexOfEdge {X : SSet.{u}} {a b : X _⦋0⦌}
    (e : Edge a b) :
    arrowVertexEquiv X (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) =
      SSet.yonedaEquiv.symm e.edge := by
  rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq]
  dsimp only [arrowVertexEquiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  exact MonoidalClosed.uncurry'_curry' (SSet.yonedaEquiv.symm e.edge)

private theorem uncurry_yonedaEquiv_symm_arrowVertexOfEdge {X : SSet.{u}} {a b : X _⦋0⦌}
    (e : Edge a b) :
    uncurry (SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [uncurry_yonedaEquiv_symm_eq_fst_comp_arrowVertexEquiv, arrowVertexEquiv_arrowVertexOfEdge]

private theorem sphereRightCone_const_vertex_comp_proj (m : ℕ) :
    (SSet.const (sphereRightConeVertex.{u} m) : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
      sphereRightConeProj m = stdSimplex.δ (0 : Fin 2) := by
  rw [const_sphereRightConeVertex, sphereRightConeProj, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp, simplicialJoinInr_zero_zero_comp_stdIso]

private theorem overcategoryJoinDiagram_const_eq {X : SSet.{u + 1}} (m : ℕ) {S : X _⦋0⦌}
    (v : (sliceAt X S) _⦋0⦌) :
    overcategoryJoinDiagram (SSet.const S)
      (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) =
    sphereRightConeProj m ≫ SSet.yonedaEquiv.symm (overVertexEdgeStruct S v).edge := by
  have hconst : (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hconst, overcategoryJoinDiagram_comp, sphereRightConeProj, Category.assoc]
  congr 1
  dsimp only [overcategoryJoinDiagram]
  rw [← simplicialOvercategoryVertexEquiv_apply_val]
  change _ = (simplicialJoinStdIso 0 0).hom ≫
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge S v))
  rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]

/-- Restricting a cone `r : Δ[0] ⋆ (∂Δ[m+3] ⋆ Δ[0]) ⟶ X` on `p_L ≫ f` to the cone point `v_L`
yields a vertex of `X_{/S}` (where `S = f(1)`). -/
private def rightConeSliceVertex {X : SSet.{u + 1}} {m : ℕ} {S : X _⦋0⦌}
    {d : sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (sphereRightConeVertex m) = S)
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r = d) : (sliceAt X S) _⦋0⦌ :=
  (simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m))
    (by
      rw [SSet.const_comp, hd])).app (op ⦋0⦌) (coneSliceVertex r hr)

set_option backward.isDefEq.respectTransparency false in
/-- For `r = overcategoryAmbientCone (const S) q` where `q : Δ[0] ⋆ ∂Δ[m+3] ⟶ X_{/S}`,
`rightConeSliceVertex` recovers `limitConeApex q` in `X_{/S}`! -/
private theorem rightConeSliceVertex_overcategoryAmbientCone {X : SSet.{u + 1}} {m : ℕ}
    {S : X _⦋0⦌} {v : (sliceAt X S) _⦋0⦌}
    (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) :
    have hd : (overcategoryJoinDiagram (SSet.const S) (SSet.const v :
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S)).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S := by
      have h1 : (SSet.const (sphereRightConeVertex m) :
          (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
          overcategoryJoinDiagram (SSet.const S)
            (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) =
          SSet.const S := by
        rw [const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
      exact h2
    have hr : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const S) q =
        overcategoryJoinDiagram (SSet.const S) (SSet.const v) := by
      rw [simplicialJoinInr_overcategoryAmbientCone, hq]
    rightConeSliceVertex hd hr = limitConeApex q := by
  intro hd hr
  apply (simplicialOvercategoryVertexEquiv (SSet.const S)).injective
  apply Subtype.ext
  dsimp only [rightConeSliceVertex]
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex, Equiv.apply_symm_apply]
  dsimp only
  rw [overcategoryAmbientCone_eq, const_sphereRightConeVertex]
  change (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          simplicialJoinInr (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv) ≫
      overcategoryJoinDiagram (SSet.const S) q = _
  have hassoc : simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        simplicialJoinInr (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv =
      simplicialJoinBifunctor.map
        (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinAssociator
      (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator _ _ _).symm
  rw [hassoc]
  change simplicialJoinBifunctor.map
      (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫ overcategoryJoinDiagram (SSet.const S) q = _
  rw [← overcategoryJoinDiagram_comp, simplicialOvercategoryVertexEquiv_apply_val]
  dsimp only [overcategoryJoinDiagram, limitConeApex]
  rw [Equiv.symm_apply_apply]

/-- Canonical isomorphism `rightConeSliceVertex hd₁ hr₁ ≅ rightConeSliceVertex hd₂ hr₂` in `h(X_{/S})`
between two limit cones `r₁, r₂` on the same diagram `d : sphereRightCone m ⟶ X`. -/
private def rightConeSliceIso {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S : X _⦋0⦌}
    {d : sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (sphereRightConeVertex m) = S)
    {r₁ r₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d) (hlim₁ : IsLimitDiagram r₁)
    (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d) (hlim₂ : IsLimitDiagram r₂) :
    HomotopyCategory.mk (rightConeSliceVertex hd hr₁) ≅
      HomotopyCategory.mk (rightConeSliceVertex hd hr₂) :=
  (SSet.mapHomotopyCategory (simplicialOvercategoryRestrict
    (SSet.const (sphereRightConeVertex m)) (by rw [SSet.const_comp, hd]))).mapIso
    (limitConeIso hr₁ hlim₁ hr₂ hlim₂)

private theorem rightConeSliceIso_refl {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S : X _⦋0⦌}
    {d : sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (sphereRightConeVertex m) = S)
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r = d) (hlim : IsLimitDiagram r) :
    (rightConeSliceIso hd hr hlim hr hlim).hom = 𝟙 _ := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  let F := SSet.mapHomotopyCategory (simplicialOvercategoryRestrict
    (SSet.const (sphereRightConeVertex m)) (by rw [SSet.const_comp, hd]) :
      simplicialOvercategory d ⟶ sliceAt X S)
  have t := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim hr))).isTerminal_homotopyCategory.some
  have hid : (limitConeIso hr hlim hr hlim).hom = 𝟙 _ := t.hom_ext _ _
  exact (congrArg F.map hid).trans (CategoryTheory.Functor.map_id F (HomotopyCategory.mk (coneSliceVertex r hr)))

private theorem rightConeSliceIso_trans {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S : X _⦋0⦌}
    {d : sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (sphereRightConeVertex m) = S)
    {r₁ r₂ r₃ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d) (hlim₁ : IsLimitDiagram r₁)
    (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d) (hlim₂ : IsLimitDiagram r₂)
    (hr₃ : simplicialJoinInr _ _ ≫ r₃ = d) (hlim₃ : IsLimitDiagram r₃) :
    (rightConeSliceIso hd hr₁ hlim₁ hr₂ hlim₂).hom ≫
        (rightConeSliceIso hd hr₂ hlim₂ hr₃ hlim₃).hom =
      (rightConeSliceIso hd hr₁ hlim₁ hr₃ hlim₃).hom := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  let F := SSet.mapHomotopyCategory (simplicialOvercategoryRestrict
    (SSet.const (sphereRightConeVertex m)) (by rw [SSet.const_comp, hd]) :
      simplicialOvercategory d ⟶ sliceAt X S)
  have t₃ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim₃ hr₃))).isTerminal_homotopyCategory.some
  have hcomp : (limitConeIso hr₁ hlim₁ hr₂ hlim₂).hom ≫ (limitConeIso hr₂ hlim₂ hr₃ hlim₃).hom =
      (limitConeIso hr₁ hlim₁ hr₃ hlim₃).hom := t₃.hom_ext _ _
  exact (CategoryTheory.Functor.map_comp F (limitConeIso hr₁ hlim₁ hr₂ hlim₂).hom
    (limitConeIso hr₂ hlim₂ hr₃ hlim₃).hom).symm.trans (congrArg F.map hcomp)

/-- Given a `1`-simplex `sArr : Δ[1] ⟶ Fun(Δ¹, X)` (a square in `X` from `f₀` to `f₁` over
`e : Edge S Y`), its transposed diagram `sphereRightCone m ⟶ Fun(Δ¹, X)` has endpoints
`p_L ≫ f₀` and `p_L ≫ f₁`. -/
private def arrowEdgeRightDiagram {X : SSet.{u + 1}} (m : ℕ)
    (sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    sphereRightCone.{u} m ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  sphereRightConeProj m ≫ curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr)

private theorem arrowEdgeRightDiagram_eval {X : SSet.{u + 1}} (m : ℕ)
    (sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) (i : Fin 2) :
    arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i =
      sphereRightConeProj m ≫
        SSet.yonedaEquiv.symm (arrowVertexEdge (sArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge := by
  dsimp only [arrowEdgeRightDiagram]
  rw [Category.assoc]
  congr 1
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have hbraid : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) i ≫
      (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm i) :
          (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
  rw [← Category.assoc, hbraid, Category.assoc, ← uncurry_natural_left]
  have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sArr =
      SSet.yonedaEquiv.symm (sArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  rw [hconst]
  exact (Equiv.symm_apply_apply _ _).symm

private abbrev rightConeEval {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (sphereRightConeVertex m)) ≫ R

private abbrev rightConeArr {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry (rightConeEval R))

private theorem rightConeArr_target {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr) :
    rightConeArr R ≫ arrowEndpoint X 1 = 𝟙 Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [Category.id_comp, rightConeArr, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have hbraid : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) 1 ≫
      (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_zero_eq_const,
        SSet.comp_const]
  rw [← Category.assoc, hbraid, Category.assoc, ← uncurry_natural_left]
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ rightConeEval R =
      stdSimplex.δ (0 : Fin 2) ≫
        curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr) := by
    dsimp only [rightConeEval]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [← simplicialJoinInr_zero_zero_comp_stdIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, h1, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hR,
      arrowEdgeRightDiagram, ← Category.assoc, sphereRightCone_const_vertex_comp_proj]
  rw [hδ₀, uncurry_natural_left, ← Category.assoc, ← hbraid, Category.assoc, uncurry_curry]
  have hsym : (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
      (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc (β_ _ _).hom, hsym, Category.id_comp]
  have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) 1 ≫
      uncurry sArr = sArr ≫ arrowEndpoint X 1 := by
    conv_rhs => rw [← curry_uncurry sArr]
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact h1.trans hs_tgt

private theorem rightConeArr_vertex {X : SSet.{u + 1}} {m : ℕ}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr)
    (i : Fin 2) {Z : X _⦋0⦌}
    (hd : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌)
      (sphereRightConeVertex m) = Z) :
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ rightConeArr R =
    SSet.yonedaEquiv.symm ((overcategoryArrow (SSet.const Z)).app (op ⦋0⦌)
      (rightConeSliceVertex hd (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by
        rw [← Category.assoc, hR]))) := by
  apply SSet.yonedaEquiv.injective
  apply (arrowVertexEquiv X).injective
  rw [Equiv.apply_symm_apply]
  have hRHS : arrowVertexEquiv X ((overcategoryArrow (SSet.const Z)).app (op ⦋0⦌)
      (rightConeSliceVertex hd (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by
        rw [← Category.assoc, hR]))) = rightConeEval R ≫ arrowEndpoint X i := by
    apply SSet.yonedaEquiv.injective
    change (arrowVertexEdge ((overcategoryArrow (SSet.const Z)).app (op ⦋0⦌) _)).edge = _
    rw [arrowVertexEdge_overcategoryArrow]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge Z _)) = _
    rw [Equiv.symm_apply_apply, overVertexEdge]
    dsimp only [rightConeSliceVertex]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    dsimp only [rightConeEval]
    simp only [Category.assoc]
  rw [hRHS]
  have hLHS : arrowVertexEquiv X (SSet.yonedaEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ rightConeArr R)) =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          rightConeArr R) := by
    have h1 : SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          rightConeArr R)) =
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          rightConeArr R := Equiv.symm_apply_apply _ _
    dsimp only [arrowVertexEquiv, Equiv.trans_apply]
    change lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)) = _
    rw [h1]
  rw [hLHS, uncurry_natural_left, ← Category.assoc]
  dsimp only [rightConeArr]
  rw [uncurry_curry, ← Category.assoc]
  have hfac : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
      ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm i) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) ≫
      (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) i := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
  rw [Category.assoc (lift _ _), hfac]
  have h2 : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) i ≫
      uncurry (rightConeEval R) = rightConeEval R ≫ arrowEndpoint X i := by
    conv_rhs => rw [← curry_uncurry (rightConeEval R)]
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact h2

/-- Restricting a cone `R : Δ[0] ⋆ sphereRightCone m ⟶ Fun(Δ¹, X)` on `arrowEdgeRightDiagram m sArr`
to `sphereRightConeVertex m` and transposing gives an edge in `ArrowsOver e` between
`rightConeSliceVertex` of `R ≫ arrowEndpoint X 0` and `R ≫ arrowEndpoint X 1`. -/
private def rightConeOverEdgeOfCone {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr)
    (hd₀ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S)
    (hd₁ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = Y) :
    Edge
      ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (rightConeSliceVertex hd₀ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by
          rw [← Category.assoc, hR])))
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (rightConeSliceVertex hd₁ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by
          rw [← Category.assoc, hR]))) := by
  let mArr : (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver e :=
    pullback.lift (rightConeArr R) (𝟙 Δ[1]) (rightConeArr_target hs_tgt hR)
  refine Edge.mk (SSet.yonedaEquiv mArr) ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, stdSimplex.δ_one_eq_const, rightConeArr_vertex hR 0 hd₀,
        SSet.yonedaEquiv_symm_comp]
      have hsrc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofSource_toArrow e) (op ⦋0⦌))
        (rightConeSliceVertex hd₀ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by
          rw [← Category.assoc, hR]))
      exact congrArg SSet.yonedaEquiv.symm hsrc.symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
      have hsrc : (ArrowsOver.toInterval e).app (op ⦋0⦌)
          ((ArrowsOver.ofSource e).app (op ⦋0⦌)
            (rightConeSliceVertex hd₀ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by
              rw [← Category.assoc, hR]))) = stdSimplex.obj₀Equiv.symm 0 :=
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofSource_toInterval e) (op ⦋0⦌)) _).trans
          (const_app_zero _ _)
      change stdSimplex.δ (1 : Fin 2) = SSet.yonedaEquiv.symm _
      rw [hsrc, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_one_eq_const]
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, stdSimplex.δ_zero_eq_const, rightConeArr_vertex hR 1 hd₁,
        SSet.yonedaEquiv_symm_comp]
      have htgt := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow e) (op ⦋0⦌))
        (rightConeSliceVertex hd₁ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by
          rw [← Category.assoc, hR]))
      exact congrArg SSet.yonedaEquiv.symm htgt.symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
      have htgt : (ArrowsOver.toInterval e).app (op ⦋0⦌)
          ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
            (rightConeSliceVertex hd₁ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by
              rw [← Category.assoc, hR]))) = stdSimplex.obj₀Equiv.symm 1 :=
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofTarget_toInterval e) (op ⦋0⦌)) _).trans
          (const_app_zero _ _)
      change stdSimplex.δ (0 : Fin 2) = SSet.yonedaEquiv.symm _
      rw [htgt, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const]

private theorem arrowEdgeRightDiagram_vertex {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge) :
    (arrowEdgeRightDiagram m sArr).app (op ⦋0⦌) (sphereRightConeVertex m) =
      LeanFormalizations.Quasicategories.arrowVertexOfEdge e := by
  apply (arrowVertexEquiv X).injective
  have h1 : (SSet.const (sphereRightConeVertex m) : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
      arrowEdgeRightDiagram m sArr =
      stdSimplex.δ (0 : Fin 2) ≫ curry ((β_ Δ[1] Δ[1]).hom ≫ uncurry sArr) := by
    dsimp only [arrowEdgeRightDiagram]
    rw [← Category.assoc, sphereRightCone_const_vertex_comp_proj]
  have h2 : (arrowEdgeRightDiagram m sArr).app (op ⦋0⦌) (sphereRightConeVertex m) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry ((β_ Δ[1] Δ[1]).hom ≫ uncurry sArr)) := by
    have h3 := congrArg SSet.yonedaEquiv h1
    rw [SSet.const_comp, SSet.yonedaEquiv_const] at h3
    exact h3
  rw [h2, arrowVertexEquiv_arrowVertexOfEdge]
  change lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)) = SSet.yonedaEquiv.symm e.edge
  rw [Equiv.symm_apply_apply, uncurry_natural_left, ← Category.assoc, uncurry_curry,
    ← Category.assoc]
  have hfac : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
      ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ (β_ Δ[1] Δ[1]).hom =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) 1 := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_zero_eq_const,
        SSet.comp_const]
  rw [Category.assoc (lift _ _), hfac]
  have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) 1 ≫
      uncurry sArr = sArr ≫ arrowEndpoint X 1 := by
    conv_rhs => rw [← curry_uncurry sArr]
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact h1.trans hs_tgt

private theorem rightConeOverEdgeOfCone_side_vertex {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌}
    {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    (i : Fin 2) {Z : X _⦋0⦌}
    (hdZ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌)
      (sphereRightConeVertex m) = Z)
    (hEv : (arrowEndpoint X i).app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) = Z)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr) :
    let restArr : simplicialOvercategory (arrowEdgeRightDiagram m sArr) ⟶
        BandedGerbeEMAdapter.arrowSlice e :=
      simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m))
        (by rw [SSet.const_comp, arrowEdgeRightDiagram_vertex hs_tgt])
    let G : BandedGerbeEMAdapter.arrowSlice e ⟶ sliceAt X Z :=
      pointSliceMap (arrowEndpoint X i) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hEv)).hom
    G.app (op ⦋0⦌) (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) =
      rightConeSliceVertex hdZ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by
        rw [← Category.assoc, hR]) := by
  intro restArr G
  apply (simplicialOvercategoryVertexEquiv (SSet.const Z)).injective
  apply Subtype.ext
  have hEqG : ∀ (a b : X _⦋0⦌) (hab : a = b) (w : (sliceAt X a) _⦋0⦌),
      (simplicialOvercategoryVertexEquiv (SSet.const b)
        ((eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hab)).hom.app (op ⦋0⦌) w)).val =
      (simplicialOvercategoryVertexEquiv (SSet.const a) w).val := by
    intro a b hab w; subst hab; rfl
  dsimp only [G, restArr, rightConeSliceVertex, pointSliceMap]
  change (simplicialOvercategoryVertexEquiv (SSet.const Z)
    ((eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
      hEv)).hom.app (op ⦋0⦌) ((simplicialOvercategoryChange _ _ _ _).app (op ⦋0⦌) _))).val = _
  rw [hEqG _ _ hEv, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex, Equiv.apply_symm_apply,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex, Equiv.apply_symm_apply]
  dsimp only
  simp only [Category.assoc]

private theorem rightConeOverEdgeOfCone_edge_eq {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌}
    {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    (hd₀ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (sphereRightConeVertex m) = S)
    (hd₁ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (sphereRightConeVertex m) = Y)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr) :
    let restArr : simplicialOvercategory (arrowEdgeRightDiagram m sArr) ⟶
        BandedGerbeEMAdapter.arrowSlice e :=
      simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m))
        (by rw [SSet.const_comp, arrowEdgeRightDiagram_vertex hs_tgt])
    (BandedGerbeEMAdapter.arrowSliceEdge e (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))).edge =
    (rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁).edge := by
  intro restArr
  apply SSet.yonedaEquiv.symm.injective
  have h1 : SSet.yonedaEquiv.symm (BandedGerbeEMAdapter.arrowSliceEdge e
      (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))).edge =
      IntervalCorrespondence.intervalEdge (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) ≫
        BandedGerbeEMAdapter.arrowSliceNatural e :=
    Equiv.symm_apply_apply _ _
  have h2 : SSet.yonedaEquiv.symm (rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁).edge =
      pullback.lift (rightConeArr R) (𝟙 Δ[1]) (rightConeArr_target hs_tgt hR) := by
    dsimp only [rightConeOverEdgeOfCone]
    exact Equiv.symm_apply_apply _ _
  rw [h1, h2]
  apply pullback.hom_ext
  · rw [Category.assoc, BandedGerbeEMAdapter.arrowSliceNatural, pullback.lift_fst,
      pullback.lift_fst, BandedGerbeEMAdapter.swapArrow, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, rightConeArr, uncurry_curry, ← Category.assoc]
    have hcone : rightConeEval R =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
          uncurry (SSet.yonedaEquiv.symm (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) ≫
            overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))) := by
      have hv : SSet.yonedaEquiv.symm (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) ≫
          overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) =
          SSet.yonedaEquiv.symm ((overcategoryArrow _).app (op ⦋0⦌)
            (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))) :=
        SSet.yonedaEquiv_symm_comp _ _
      rw [hv]
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (rightConeEval R) = (arrowVertexEdge ((overcategoryArrow _).app (op ⦋0⦌)
        (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)))).edge
      rw [arrowVertexEdge_overcategoryArrow]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      change rightConeEval R = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge _ _))
      rw [Equiv.symm_apply_apply, overVertexEdge]
      dsimp only [restArr, rightConeEval]
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        coneSliceVertex, Equiv.apply_symm_apply]
    have h4 : uncurry (rightConeEval R) =
        ((Δ[1] : SSet.{u + 1}) ◁ lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _)) ≫
        ((Δ[1] : SSet.{u + 1}) ◁
          ((Δ[1] : SSet.{u + 1}) ◁
            SSet.yonedaEquiv.symm (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)))) ≫
        uncurry (uncurry (overcategoryArrow
          (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)))) := by
      rw [hcone, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left]
    rw [h4, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [Category.assoc, BandedGerbeEMAdapter.arrowSliceNatural, pullback.lift_snd,
      pullback.lift_snd, IntervalCorrespondence.intervalEdge, lift_snd]

set_option maxHeartbeats 400000 in
/-- Two limit cones `R₁, R₂` on `arrowEdgeRightDiagram m sArr` induce the same morphism in
`h(ArrowsOver e)` after conjugating by `rightConeSliceIso`. -/
private theorem rightConeOverEdgeOfCone_natural {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    (hd₀ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S)
    (hd₁ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = Y)
    {R₁ R₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR₁ : simplicialJoinInr _ _ ≫ R₁ = arrowEdgeRightDiagram m sArr)
    (hlim₁ : IsLimitDiagram R₁)
    (hlim₁₀ : IsLimitDiagram (R₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (R₁ ≫ arrowEndpoint X 1))
    (hR₂ : simplicialJoinInr _ _ ≫ R₂ = arrowEdgeRightDiagram m sArr)
    (hlim₂ : IsLimitDiagram R₂)
    (hlim₂₀ : IsLimitDiagram (R₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (R₂ ≫ arrowEndpoint X 1)) :
    homMk (rightConeOverEdgeOfCone hs_tgt hR₁ hd₀ hd₁) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e)
          (rightConeSliceIso hd₁
            (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR₁])
            hlim₁₁
            (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR₂])
            hlim₂₁).hom =
      homotopyCategoryMap (ArrowsOver.ofSource e)
          (rightConeSliceIso hd₀
            (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₁])
            hlim₁₀
            (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₂])
            hlim₂₀).hom ≫
        homMk (rightConeOverEdgeOfCone hs_tgt hR₂ hd₀ hd₁) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let d := arrowEdgeRightDiagram m sArr
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (d ≫ arrowEndpoint X 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (d ≫ arrowEndpoint X 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨em, hem⟩ : ∃ em : Edge (coneSliceVertex R₁ hR₁) (coneSliceVertex R₂ hR₂),
      homMk em = (limitConeIso hR₁ hlim₁ hR₂ hlim₂).hom :=
    exists_edge_of_homotopyCategory_hom (limitConeIso hR₁ hlim₁ hR₂ hlim₂).hom
  let restArr : simplicialOvercategory d ⟶ BandedGerbeEMAdapter.arrowSlice e :=
    simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m))
      (by rw [SSet.const_comp, arrowEdgeRightDiagram_vertex hs_tgt])
  let σAS := em.map restArr
  have hNat := BandedGerbeEMAdapter.arrowSliceEdge_naturality e σAS
  have hSide (i : Fin 2) {Z : X _⦋0⦌}
      (hdZ : (d ≫ arrowEndpoint X i).app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
      (hEv : (arrowEndpoint X i).app (op ⦋0⦌)
          (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) = Z)
      (hl₁ : IsLimitDiagram (R₁ ≫ arrowEndpoint X i))
      (hl₂ : IsLimitDiagram (R₂ ≫ arrowEndpoint X i)) :
      let G : BandedGerbeEMAdapter.arrowSlice e ⟶ sliceAt X Z :=
        pointSliceMap (arrowEndpoint X i) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
          (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
            hEv)).hom
      homMk ((σAS.map G).ofEq
          (rightConeOverEdgeOfCone_side_vertex hs_tgt i hdZ hEv hR₁)
          (rightConeOverEdgeOfCone_side_vertex hs_tgt i hdZ hEv hR₂)) =
        (rightConeSliceIso hdZ
          (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR₁])
          hl₁
          (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR₂])
          hl₂).hom := by
    intro G
    let post : simplicialOvercategory d ⟶ simplicialOvercategory (d ≫ arrowEndpoint X i) :=
      simplicialOvercategoryChange d (𝟙 _) (arrowEndpoint X i) (Category.id_comp _)
    let restZ : simplicialOvercategory (d ≫ arrowEndpoint X i) ⟶ sliceAt X Z :=
      simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m))
        (by rw [SSet.const_comp, hdZ])
    have hComm : restArr ≫ G = post ≫ restZ := by
      apply (simplicialOvercategoryHomEquiv (SSet.const Z) _).injective
      apply Subtype.ext
      have hEqG : ∀ (a b : X _⦋0⦌) (hab : a = b) (T : SSet.{u + 1})
          (k : T ⟶ sliceAt X a),
          (simplicialOvercategoryHomEquiv (SSet.const b) T
            (k ≫ (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
              hab)).hom)).val =
          (simplicialOvercategoryHomEquiv (SSet.const a) T k).val := by
        intro a b hab T k; subst hab; simp
      dsimp only [G, restArr, post, restZ, pointSliceMap]
      rw [← Category.assoc, hEqG _ _ hEv, simplicialOvercategoryHomEquiv_change,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp,
        simplicialOvercategoryHomEquiv_restrict,
        ← Category.id_comp (simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m)) _),
        simplicialOvercategoryHomEquiv_restrict,
        ← Category.id_comp (simplicialOvercategoryChange d (𝟙 _) (arrowEndpoint X i) _),
        simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.assoc]
    have hPostV (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ Arr)
        (hR : simplicialJoinInr _ _ ≫ R = d) :
        post.app (op ⦋0⦌) (coneSliceVertex R hR) =
          coneSliceVertex (R ≫ arrowEndpoint X i) (by rw [← Category.assoc, hR]) := by
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      dsimp only [post]
      rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_change, ← prod_id,
        CategoryTheory.Functor.map_id, Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val,
        Equiv.apply_symm_apply]
    have : (simplicialOvercategory (d ≫ arrowEndpoint X i)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hTerm :
        homMk ((em.map post).ofEq (hPostV R₁ hR₁) (hPostV R₂ hR₂)) =
        (limitConeIso (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR₁])
          hl₁ (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR₂])
          hl₂).hom := by
      have t₂ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hl₂
          (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X i) = d ≫ arrowEndpoint X i by
            rw [← Category.assoc, hR₂])))).isTerminal_homotopyCategory.some
      exact t₂.hom_ext _ _
    have hMap : (rightConeSliceIso hdZ
          (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR₁])
          hl₁
          (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR₂])
          hl₂).hom =
        homMk (((em.map post).ofEq (hPostV R₁ hR₁) (hPostV R₂ hR₂)).map restZ) := by
      change (SSet.mapHomotopyCategory restZ).map (limitConeIso _ hl₁ _ hl₂).hom = _
      rw [← hTerm]
      rfl
    rw [hMap]
    apply congrArg homMk
    apply Edge.ext
    change ((restArr ≫ G).app (op ⦋1⦌)) em.edge = ((post ≫ restZ).app (op ⦋1⦌)) em.edge
    rw [hComm]
  have hS0 := hSide 0 hd₀ (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)
    hlim₁₀ hlim₂₀
  have hS1 := hSide 1 hd₁ (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)
    hlim₁₁ hlim₂₁
  have hKey {a₁ a₂ : (sliceAt X S) _⦋0⦌} {b₁ b₂ : (sliceAt X Y) _⦋0⦌}
      {a₁' a₂' : (sliceAt X S) _⦋0⦌} {b₁' b₂' : (sliceAt X Y) _⦋0⦌}
      (ha₁ : a₁ = a₁') (ha₂ : a₂ = a₂') (hb₁ : b₁ = b₁') (hb₂ : b₂ = b₂')
      (f₁ : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a₁) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b₁))
      (f₁' : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a₁') ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b₁'))
      (hf₁ : f₁.edge = f₁'.edge)
      (f₂ : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a₂) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b₂))
      (f₂' : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a₂') ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b₂'))
      (hf₂ : f₂.edge = f₂'.edge)
      (g₀ : Edge a₁ a₂) (g₁ : Edge b₁ b₂)
      (hsq : homMk f₁ ≫ homMk (g₁.map (ArrowsOver.ofTarget e)) =
        homMk (g₀.map (ArrowsOver.ofSource e)) ≫ homMk f₂) :
      homMk f₁' ≫ homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk (g₁.ofEq hb₁ hb₂)) =
        homotopyCategoryMap (ArrowsOver.ofSource e) (homMk (g₀.ofEq ha₁ ha₂)) ≫ homMk f₂' := by
    subst ha₁ ha₂ hb₁ hb₂
    rw [Edge.ext hf₁, Edge.ext hf₂] at hsq
    exact hsq
  rw [← hS0, ← hS1]
  exact hKey _ _ _ _ _ _ (rightConeOverEdgeOfCone_edge_eq hs_tgt hd₀ hd₁ hR₁)
    _ _ (rightConeOverEdgeOfCone_edge_eq hs_tgt hd₀ hd₁ hR₂) _ _ hNat

set_option maxHeartbeats 400000 in
/-- **Identity law for `rightConeOverEdgeOfCone`:** for a constant `1`-simplex
`sArr = const (overcategoryArrow (const S) v)` over `Edge.id S` and any cone `r` on
`overcategoryJoinDiagram (const S) (const v)`, the constant arrow cone `R = r ≫ constArrow X`
gives `idArrowOverId S (rightConeSliceVertex ... r)`! -/
private theorem rightConeOverEdgeOfCone_id {X : SSet.{u + 1}} {m : ℕ} {S : X _⦋0⦌}
    (v : (sliceAt X S) _⦋0⦌)
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r =
      overcategoryJoinDiagram (SSet.const S)
        (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S)) :
    let sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) v)
    have hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm (Edge.id S).edge := by
      have h1 : sArr ≫ arrowEndpoint X 1 = SSet.const S := by
        dsimp only [sArr]
        rw [SSet.const_comp]
        congr 1
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (overcategoryArrow_arrowEndpoint_one_law S) (op ⦋0⦌)) v
        exact h.trans (const_app_zero _ _)
      rw [h1]
      apply SSet.yonedaEquiv.injective
      have h2 : (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X) =
          stdSimplex.σ (0 : Fin 1) ≫ SSet.const S := (SSet.comp_const _ _).symm
      rw [h2, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
        Edge.id_edge]
    have hR : simplicialJoinInr _ _ ≫ (r ≫ constArrow X) = arrowEdgeRightDiagram m sArr := by
      rw [← Category.assoc, hr, overcategoryJoinDiagram_const_eq, arrowEdgeRightDiagram,
        Category.assoc]
      congr 1
      apply uncurry_injective
      rw [constArrow, ← curry_natural_left, uncurry_curry, uncurry_curry, whiskerLeft_snd]
      have hDirect : (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr =
          snd (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
            SSet.yonedaEquiv.symm (overVertexEdgeStruct S v).edge := by
        have h2 : sArr = stdSimplex.isTerminalObj₀.from Δ[1] ≫
            SSet.yonedaEquiv.symm ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) v) := by
          rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        rw [h2, uncurry_natural_left, ← Category.assoc]
        have h3 : (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
            ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) =
            snd (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
              lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [h3, Category.assoc]
        have h4 : arrowVertexEquiv X ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) v) =
            SSet.yonedaEquiv.symm (overVertexEdgeStruct S v).edge := by
          apply SSet.yonedaEquiv.injective
          change (arrowVertexEdge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) v)).edge = _
          rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
        exact congrArg (snd _ _ ≫ ·) h4
      exact hDirect.symm
    have hd (i : Fin 2) : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S := by
      have h1 : arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i =
          overcategoryJoinDiagram (SSet.const S)
            (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) := by
        rw [← hR, Category.assoc, Category.assoc, constArrow_comp_arrowEndpoint, Category.comp_id, hr]
      rw [h1]
      have h2 : (SSet.const (sphereRightConeVertex m) :
          (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
          overcategoryJoinDiagram (SSet.const S)
            (SSet.const v : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) = SSet.const S := by
        rw [const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
      have h3 := congrArg SSet.yonedaEquiv h2
      rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
    (rightConeOverEdgeOfCone hs_tgt hR (hd 0) (hd 1)).edge =
      (idArrowOverId S (rightConeSliceVertex (hd 0)
        (show simplicialJoinInr _ _ ≫ ((r ≫ constArrow X) ≫ arrowEndpoint X 0) = _ by
          rw [← Category.assoc, hR]))).edge := by
  intro sArr hs_tgt hR hd
  apply SSet.yonedaEquiv.symm.injective
  have h1 : SSet.yonedaEquiv.symm (rightConeOverEdgeOfCone hs_tgt hR (hd 0) (hd 1)).edge =
      pullback.lift (rightConeArr (r ≫ constArrow X)) (𝟙 Δ[1]) (rightConeArr_target hs_tgt hR) := by
    dsimp only [rightConeOverEdgeOfCone]
    exact Equiv.symm_apply_apply _ _
  rw [h1, yonedaEquiv_symm_idArrowOverId, constOverId]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, lift_fst_assoc, SSet.const_comp]
    apply uncurry_injective
    rw [rightConeArr, uncurry_curry]
    have heval : rightConeEval (r ≫ constArrow X) =
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (sphereRightConeVertex m)) ≫ r) ≫
          constArrow X := by
      simp only [rightConeEval, Category.assoc]
    rw [heval]
    dsimp only [constArrow]
    rw [← curry_natural_left, uncurry_curry, whiskerLeft_snd]
    have hbraid_snd : (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
        snd (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) =
        fst (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) := by simp
    rw [← Category.assoc, hbraid_snd]
    have hr0 : simplicialJoinInr _ _ ≫ ((r ≫ constArrow X) ≫ arrowEndpoint X 0) =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by
      rw [← Category.assoc, hR]
    have hRHS : uncurry (SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        (rightConeSliceVertex (hd 0) hr0))) =
        fst (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (sphereRightConeVertex m)) ≫ r) := by
      have h2 : (SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
          (rightConeSliceVertex (hd 0) hr0)) : (Δ[1] : SSet.{u + 1}) ⟶ _) =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫
            SSet.yonedaEquiv.symm ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
              (rightConeSliceVertex (hd 0) hr0)) := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [h2, uncurry_natural_left]
      have h3 : (Δ[1] : SSet.{u + 1}) ◁ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
          fst (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
            lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h3, Category.assoc]
      congr 1
      change arrowVertexEquiv X ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) _) = _
      apply SSet.yonedaEquiv.injective
      change (arrowVertexEdge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) _)).edge = _
      rw [arrowVertexEdge_overcategoryArrow]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge S _)) = _
      rw [Equiv.symm_apply_apply, overVertexEdge]
      dsimp only [rightConeSliceVertex]
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        coneSliceVertex, Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc r, constArrow_comp_arrowEndpoint, Category.comp_id]
    exact hRHS.symm
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, lift_snd]

private theorem triangleFace_comp_arrowEndpoint_eq (X : SSet.{u + 1}) (k : Fin 3) (i : Fin 2)
    (v : Fin 3) (hv : (SimplexCategory.δ k).toOrderHom i = v) :
    triangleFace X k ≫ arrowEndpoint X i = evalAtVertex (stdSimplex.obj₀Equiv.symm v) X := by
  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      stdSimplex.δ k = SSet.const (stdSimplex.obj₀Equiv.symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective
    exact hv
  rw [← Category.id_comp (evalAtVertex _ X), comp_evalAtVertex, uncurry_id_eq_ev,
    ← curry_uncurry (triangleFace X k), LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    ← Category.id_comp (triangleFace X k), uncurry_comp_triangleFace, uncurry_id_eq_ev,
    ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst,
      LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    rw [lift_fst_assoc, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from _), Category.assoc, h1,
      SSet.comp_const]
  · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]

private abbrev rightConeCompEval {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj X :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (sphereRightConeVertex m)) ≫ R

private abbrev rightConeCompArr {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X) :
    (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[2] : SSet.{u + 1})).hom ≫ uncurry (rightConeCompEval R))

private theorem rightConeCompArr_target {X : SSet.{u + 1}} {m : ℕ}
    {S₀ S₁ S₂ : X _⦋0⦌} {e₁ : Edge S₀ S₁} {e₂ : Edge S₁ S₂} {e₁₂ : Edge S₀ S₂}
    (αBase : Edge.CompStruct e₁ e₂ e₁₂)
    {σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hσ_tgt : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm αBase.simplex)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R =
      sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ)) :
    rightConeCompArr R ≫ arrowEndpoint X 1 = 𝟙 Δ[2] ≫ SSet.yonedaEquiv.symm αBase.simplex := by
  rw [Category.id_comp, rightConeCompArr, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have hbraid : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[2] : SSet.{u + 1})) 1 ≫
      (β_ (Δ[1] : SSet.{u + 1}) (Δ[2] : SSet.{u + 1})).hom =
      lift (𝟙 (Δ[2] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        ((Δ[2] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_zero_eq_const,
        SSet.comp_const]
  rw [← Category.assoc, hbraid, Category.assoc, ← uncurry_natural_left]
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ rightConeCompEval R =
      stdSimplex.δ (0 : Fin 2) ≫
        curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ) := by
    dsimp only [rightConeCompEval]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [← simplicialJoinInr_zero_zero_comp_stdIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, h1, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hR,
      ← Category.assoc, sphereRightCone_const_vertex_comp_proj]
  rw [hδ₀, uncurry_natural_left, ← Category.assoc, ← hbraid, Category.assoc, uncurry_curry]
  have hsym : (β_ (Δ[1] : SSet.{u + 1}) (Δ[2] : SSet.{u + 1})).hom ≫
      (β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc (β_ _ _).hom, hsym, Category.id_comp]
  have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[2] : SSet.{u + 1})) 1 ≫
      uncurry σ = σ ≫ arrowEndpoint X 1 := by
    conv_rhs => rw [← curry_uncurry σ]
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact h1.trans hσ_tgt

private theorem rightConeCompArr_face {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X) (k : Fin 3) :
    stdSimplex.δ k ≫ rightConeCompArr R = rightConeArr (R ≫ triangleFace X k) := by
  apply uncurry_injective
  rw [rightConeCompArr, uncurry_natural_left, uncurry_curry, rightConeArr, uncurry_curry,
    ← Category.assoc]
  have h1 : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ k) ≫ (β_ Δ[1] Δ[2]).hom =
      (β_ Δ[1] Δ[1]).hom ≫ (stdSimplex.δ k ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1, Category.assoc, ← uncurry_comp_triangleFace]
  simp only [rightConeCompEval, rightConeEval, Category.assoc]

set_option maxHeartbeats 400000 in
/-- **Composition law for `rightConeOverEdgeOfCone`:** for any `2`-simplex `σ : Δ[2] ⟶ Fun(Δ¹, X)`
covering a composition triangle `αBase : Edge.CompStruct e₁ e₂ e₁₂` in `X`, a pointwise limit cone
`R : Δ[0] ⋆ sphereRightCone m ⟶ Fun(Δ[2], X)` on the transposed diagram yields a `2`-simplex in
`ArrowsOverTriangle αBase` witnessing `map₀₁ (face 2) ≫ map₁₂ (face 0) = map₀₂ (face 1)`. -/
private theorem rightConeOverEdgeOfCone_comp {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {S₀ S₁ S₂ : X _⦋0⦌} {e₁ : Edge S₀ S₁} {e₂ : Edge S₁ S₂} {e₁₂ : Edge S₀ S₂}
    (αBase : Edge.CompStruct e₁ e₂ e₁₂)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hσ_tgt : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm αBase.simplex)
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X)
    (hR : simplicialJoinInr _ _ ≫ R =
      sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ))
    (hd₀ : (arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S₀)
    (hd₁ : (arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S₁)
    (hd₂ : (arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S₂) :
    have hs_tgt (k : Fin 3) {a b : X _⦋0⦌} {ek : Edge a b}
        (hk : stdSimplex.δ k ≫ SSet.yonedaEquiv.symm αBase.simplex = SSet.yonedaEquiv.symm ek.edge) :
        (stdSimplex.δ k ≫ σ) ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm ek.edge := by
      rw [Category.assoc, hσ_tgt, hk]
    have hRface (k : Fin 3) :
        simplicialJoinInr _ _ ≫ (R ≫ triangleFace X k) =
          arrowEdgeRightDiagram m (stdSimplex.δ k ≫ σ) := by
      rw [← Category.assoc, hR, Category.assoc, arrowEdgeRightDiagram]
      congr 1
    have hFaceEnd {k₁ k₂ : Fin 3} {i₁ i₂ : Fin 2} {v : Fin 3}
        (h1 : (SimplexCategory.δ k₁).toOrderHom i₁ = v)
        (h2 : (SimplexCategory.δ k₂).toOrderHom i₂ = v) :
        triangleFace X k₁ ≫ arrowEndpoint X i₁ = triangleFace X k₂ ≫ arrowEndpoint X i₂ :=
      (triangleFace_comp_arrowEndpoint_eq X k₁ i₁ v h1).trans
        (triangleFace_comp_arrowEndpoint_eq X k₂ i₂ v h2).symm
    have hd₁' : (arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S₁ := by
      have hcomm : arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
          arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 := by
        rw [← hRface 0, ← hRface 2, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          hFaceEnd (k₁ := 0) (k₂ := 2) (i₁ := 0) (i₂ := 1) (v := 1) (by decide) (by decide)]
      rw [hcomm]; exact hd₁
    have hd₀' : (arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S₀ := by
      have hcomm : arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
          arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 := by
        rw [← hRface 1, ← hRface 2, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          hFaceEnd (k₁ := 1) (k₂ := 2) (i₁ := 0) (i₂ := 0) (v := 0) (by decide) (by decide)]
      rw [hcomm]; exact hd₀
    have hd₂' : (arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S₂ := by
      have hcomm : arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
          arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 := by
        rw [← hRface 1, ← hRface 0, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          hFaceEnd (k₁ := 1) (k₂ := 0) (i₁ := 1) (i₂ := 1) (v := 2) (by decide) (by decide)]
      rw [hcomm]; exact hd₂
    have hvEq {Z : X _⦋0⦌} {k₁ k₂ : Fin 3} {i₁ i₂ : Fin 2} {v : Fin 3}
        (h1 : (SimplexCategory.δ k₁).toOrderHom i₁ = v)
        (h2 : (SimplexCategory.δ k₂).toOrderHom i₂ = v)
        (hA : (arrowEdgeRightDiagram m (stdSimplex.δ k₁ ≫ σ) ≫ arrowEndpoint X i₁).app (op ⦋0⦌)
          (sphereRightConeVertex m) = Z)
        (hB : (arrowEdgeRightDiagram m (stdSimplex.δ k₂ ≫ σ) ≫ arrowEndpoint X i₂).app (op ⦋0⦌)
          (sphereRightConeVertex m) = Z) :
        rightConeSliceVertex hA (show simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X k₁) ≫ arrowEndpoint X i₁) = _ by
            rw [← Category.assoc, hRface k₁]) =
        rightConeSliceVertex hB (show simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X k₂) ≫ arrowEndpoint X i₂) = _ by
            rw [← Category.assoc, hRface k₂]) := by
      apply (simplicialOvercategoryVertexEquiv (SSet.const Z)).injective
      apply Subtype.ext
      dsimp only [rightConeSliceVertex]
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        coneSliceVertex, Equiv.apply_symm_apply,
        simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        coneSliceVertex, Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc R (triangleFace X k₁), Category.assoc R (triangleFace X k₂),
        hFaceEnd h1 h2]
    have hv₀ := hvEq (v := 0) (by decide) (by decide) hd₀ hd₀'
    have hv₁ := hvEq (v := 1) (by decide) (by decide) hd₁ hd₁'
    have hv₂ := hvEq (v := 2) (by decide) (by decide) hd₂ hd₂'
    ArrowsOverTriangle.map₀₁ αBase
        (homMk (rightConeOverEdgeOfCone (hs_tgt 2 (ArrowsOverTriangle.δ₂_comp_simplex αBase))
          (hRface 2) hd₀ hd₁)) ≫
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₁ αBase).app (op ⦋0⦌) v)) hv₁) ≫
      ArrowsOverTriangle.map₁₂ αBase
        (homMk (rightConeOverEdgeOfCone (hs_tgt 0 (ArrowsOverTriangle.δ₀_comp_simplex αBase))
          (hRface 0) hd₁' hd₂)) =
    eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₀ αBase).app (op ⦋0⦌) v)) hv₀) ≫
      ArrowsOverTriangle.map₀₂ αBase
        (homMk (rightConeOverEdgeOfCone (hs_tgt 1 (ArrowsOverTriangle.δ₁_comp_simplex αBase))
          (hRface 1) hd₀' hd₂')) ≫
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₂ αBase).app (op ⦋0⦌) v)) hv₂.symm) := by
  intro hs_tgt hRface hFaceEnd hd₁' hd₀' hd₂' hvEq hv₀ hv₁ hv₂
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOverTriangle αBase :=
    pullback.lift (rightConeCompArr R) (𝟙 Δ[2]) (rightConeCompArr_target αBase hσ_tgt hR)
  have hτ2 : (ArrowsOverTriangle αBase).δ 2 (SSet.yonedaEquiv τ) =
      ((rightConeOverEdgeOfCone (hs_tgt 2 (ArrowsOverTriangle.δ₂_comp_simplex αBase))
        (hRface 2) hd₀ hd₁).map (ArrowsOverTriangle.ofEdge₀₁ αBase)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp]
    dsimp only [rightConeOverEdgeOfCone]
    change stdSimplex.δ 2 ≫ τ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ArrowsOverTriangle.ofEdge₀₁_toArrow,
        pullback.lift_fst, rightConeCompArr_face]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₁_toTriangle, pullback.lift_snd_assoc, Category.id_comp]
  have hτ0 : (ArrowsOverTriangle αBase).δ 0 (SSet.yonedaEquiv τ) =
      ((rightConeOverEdgeOfCone (hs_tgt 0 (ArrowsOverTriangle.δ₀_comp_simplex αBase))
        (hRface 0) hd₁' hd₂).map (ArrowsOverTriangle.ofEdge₁₂ αBase)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp]
    dsimp only [rightConeOverEdgeOfCone]
    change stdSimplex.δ 0 ≫ τ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ArrowsOverTriangle.ofEdge₁₂_toArrow,
        pullback.lift_fst, rightConeCompArr_face]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₁₂_toTriangle, pullback.lift_snd_assoc, Category.id_comp]
  have hτ1 : (ArrowsOverTriangle αBase).δ 1 (SSet.yonedaEquiv τ) =
      ((rightConeOverEdgeOfCone (hs_tgt 1 (ArrowsOverTriangle.δ₁_comp_simplex αBase))
        (hRface 1) hd₀' hd₂').map (ArrowsOverTriangle.ofEdge₀₂ αBase)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp]
    dsimp only [rightConeOverEdgeOfCone]
    change stdSimplex.δ 1 ≫ τ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ArrowsOverTriangle.ofEdge₀₂_toArrow,
        pullback.lift_fst, rightConeCompArr_face]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₂_toTriangle, pullback.lift_snd_assoc, Category.id_comp]
  let e₀₁ := ((rightConeOverEdgeOfCone (hs_tgt 2 (ArrowsOverTriangle.δ₂_comp_simplex αBase))
      (hRface 2) hd₀ hd₁).map (ArrowsOverTriangle.ofEdge₀₁ αBase)).ofEq
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ αBase) (op ⦋0⦌)) _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ αBase) (op ⦋0⦌)) _)
  let e₁₂ := ((rightConeOverEdgeOfCone (hs_tgt 0 (ArrowsOverTriangle.δ₀_comp_simplex αBase))
      (hRface 0) hd₁' hd₂).map (ArrowsOverTriangle.ofEdge₁₂ αBase)).ofEq
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ αBase) (op ⦋0⦌)) _).trans
      (congrArg ((ArrowsOverTriangle.ofVertex₁ αBase).app (op ⦋0⦌)) hv₁.symm))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ αBase) (op ⦋0⦌)) _)
  let e₀₂ := ((rightConeOverEdgeOfCone (hs_tgt 1 (ArrowsOverTriangle.δ₁_comp_simplex αBase))
      (hRface 1) hd₀' hd₂').map (ArrowsOverTriangle.ofEdge₀₂ αBase)).ofEq
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ αBase) (op ⦋0⦌)) _).trans
      (congrArg ((ArrowsOverTriangle.ofVertex₀ αBase).app (op ⦋0⦌)) hv₀.symm))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ αBase) (op ⦋0⦌)) _).trans
      (congrArg ((ArrowsOverTriangle.ofVertex₂ αBase).app (op ⦋0⦌)) hv₂.symm))
  have hcomp := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv τ) hτ2 hτ0 hτ1 : Edge.CompStruct e₀₁ e₁₂ e₀₂)
  dsimp only [e₀₁, e₁₂, e₀₂] at hcomp
  rw [homMk_ofEq_aux, homMk_ofEq_aux, homMk_ofEq_aux] at hcomp
  dsimp only [ArrowsOverTriangle.map₀₁, ArrowsOverTriangle.map₁₂, ArrowsOverTriangle.map₀₂]
  simpa only [homotopyCategoryMap_homMk, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id] using hcomp

/-! #### Induced cotensor and band morphisms over `ArrowsOver` -/

private theorem evalAtVertex_eq_arrowEndpoint (X : SSet.{u + 1}) (i : Fin 2) :
    evalAtVertex (stdSimplex.obj₀Equiv.symm i) X = arrowEndpoint X i := by
  rw [← Category.id_comp (evalAtVertex _ X), comp_evalAtVertex, uncurry_id_eq_ev,
    LeanFormalizations.Quasicategories.arrowEndpoint]
  congr 1

private theorem exists_arrowEdgeRightCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    ∃ R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj X,
      simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr ∧
      IsLimitDiagram R ∧
      IsLimitDiagram (R ≫ arrowEndpoint X 0) ∧
      IsLimitDiagram (R ≫ arrowEndpoint X 1) := by
  have : (sphereRightCone.{u} m).Finite := finite_rightCone_local _
  obtain ⟨R, hR, hlim, hpt⟩ := exists_pointwiseLimitDiagram (arrowEdgeRightDiagram m sArr)
    fun a ↦ hX.connectivityAmbient.exists_isLimitDiagram (sphereRightCone m) _
  refine ⟨R, hR, hlim, ?_, ?_⟩
  · rw [← evalAtVertex_eq_arrowEndpoint X 0]; exact hpt (stdSimplex.obj₀Equiv.symm 0)
  · rw [← evalAtVertex_eq_arrowEndpoint X 1]; exact hpt (stdSimplex.obj₀Equiv.symm 1)

private theorem exists_triangleRightCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    ∃ R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
        (ihom (Δ[2] : SSet.{u + 1})).obj X,
      simplicialJoinInr _ _ ≫ R =
        sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ) ∧
      ∀ k : Fin 3, IsLimitDiagram (R ≫ triangleFace X k) ∧
        IsLimitDiagram ((R ≫ triangleFace X k) ≫ arrowEndpoint X 0) ∧
        IsLimitDiagram ((R ≫ triangleFace X k) ≫ arrowEndpoint X 1) := by
  have : (sphereRightCone.{u} m).Finite := finite_rightCone_local _
  let d := sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ)
  obtain ⟨R, hR, _, hpt⟩ := exists_pointwiseLimitDiagram d
    fun a ↦ hX.connectivityAmbient.exists_isLimitDiagram (sphereRightCone m) _
  refine ⟨R, hR, fun k ↦ ?_⟩
  have hface_pt (i : Fin 2) : IsLimitDiagram ((R ≫ triangleFace X k) ≫ arrowEndpoint X i) := by
    change IsLimitDiagram (R ≫ (triangleFace X k ≫ arrowEndpoint X i))
    rw [triangleFace_comp_arrowEndpoint_eq X k i ((SimplexCategory.δ k).toOrderHom i) rfl]
    exact hpt (stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ k).toOrderHom i))
  refine ⟨isLimitDiagram_functor_of_pointwise (R ≫ triangleFace X k) fun a ↦ ?_,
    hface_pt 0, hface_pt 1⟩
  have ha : a = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv a) :=
    (stdSimplex.obj₀Equiv.symm_apply_apply a).symm
  rw [ha, evalAtVertex_eq_arrowEndpoint]
  exact hface_pt (stdSimplex.obj₀Equiv a)

private theorem arrowEdgeRightDiagram_gerbe_eval {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    let sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)
    arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
        (SSet.const (unbandedGerbeSliceVertex f_u) :
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
            sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)) ∧
    arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u))
        (SSet.const (unbandedGerbeSliceVertex g_u) :
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
            sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u)) := by
  intro sArr
  have h0 : sArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f_u := by
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sArr =
        SSet.const ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f_u) := by
      dsimp only [sArr]
      rw [← stdSimplex.δ_one_eq_const, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        s.src_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have h1 : sArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) g_u := by
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sArr =
        SSet.const ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) g_u) := by
      dsimp only [sArr]
      rw [← stdSimplex.δ_zero_eq_const, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        s.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    have h3 := congrArg SSet.yonedaEquiv h2
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
  constructor
  · rw [arrowEdgeRightDiagram_eval, h0, overcategoryJoinDiagram_const_eq, unbandedGerbeSliceVertex]
    exact congrArg (sphereRightConeProj m ≫ SSet.yonedaEquiv.symm ·)
      (overVertexEdgeStruct_overcategoryVertex
        (arrowVertexEdge ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f_u))).symm
  · rw [arrowEdgeRightDiagram_eval, h1, overcategoryJoinDiagram_const_eq, unbandedGerbeSliceVertex]
    exact congrArg (sphereRightConeProj m ≫ SSet.yonedaEquiv.symm ·)
      (overVertexEdgeStruct_overcategoryVertex
        (arrowVertexEdge ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) g_u))).symm

private theorem arrowEdgeRightDiagram_gerbe_vertex_zero {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    (arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
      arrowEndpoint X 0).app (op ⦋0⦌) (sphereRightConeVertex m) =
      (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u := by
  rw [(arrowEdgeRightDiagram_gerbe_eval s).1]
  have h1 : (SSet.const (sphereRightConeVertex m) :
      (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
      overcategoryJoinDiagram (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
        (SSet.const (unbandedGerbeSliceVertex f_u) :
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
            sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u)) =
      SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u) := by
    rw [const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
  have h2 := congrArg SSet.yonedaEquiv h1
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2

private theorem arrowEdgeRightDiagram_gerbe_vertex_one {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    (arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
      arrowEndpoint X 1).app (op ⦋0⦌) (sphereRightConeVertex m) =
      (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u := by
  rw [(arrowEdgeRightDiagram_gerbe_eval s).2]
  have h1 : (SSet.const (sphereRightConeVertex m) :
      (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫
      overcategoryJoinDiagram (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u))
        (SSet.const (unbandedGerbeSliceVertex g_u) :
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
            sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u)) =
      SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u) := by
    rw [const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
  have h2 := congrArg SSet.yonedaEquiv h1
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2

/-- Ambient limit cone on `arrowEdgeRightDiagram` associated to a gerbe `f_u`. -/
private abbrev gerbeAmbientCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X :=
  overcategoryAmbientCone (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u))
    (gerbeBandDescentData hX m f_u).q

private theorem isLimitDiagram_gerbeAmbientCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    IsLimitDiagram (gerbeAmbientCone hX m f_u) :=
  (isLimitDiagram_overcategory_iff _ _).1 (gerbeBandDescentData hX m f_u).hlim

/-- Induced morphism `D_f.cotensorApex ⟶ D_g.cotensorApex` in `h(ArrowsOver e)` computed from an
explicit pointwise limit cone `R` on `arrowEdgeRightDiagram m sArr`. -/
private theorem projection_cotensorEvaluation_eq_limitConeApex {C S : SSet.{u}} {x : C _⦋0⦌}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (k : S _⦋0⦌) :
    (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
      (cotensorEvaluation q hq k) = limitConeApex q := by
  have h1 := SSet.yonedaEquiv_symm_comp (cotensorEvaluation q hq k)
    (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [Equiv.apply_symm_apply, simplicialOvercategoryProjection_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val, cotensorEvaluation, coneSliceVertex,
    Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] at h2
  exact h2.symm

private def cotensorOverEdgeOfCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)))
    (hlim₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1)) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (gerbeBandDescentData hX m f_u).cotensorApex) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (gerbeBandDescentData hX m g_u).cotensorApex) := by
  intro e
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u
  let D_f := gerbeBandDescentData hX m f_u
  let D_g := gerbeBandDescentData hX m g_u
  let sArr := SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)
  have hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [sArr, e]
    rw [Category.assoc]
    exact SSet.yonedaEquiv_symm_comp s.edge (unbandedGerbesTarget X (m + 2))
  have hEv := arrowEdgeRightDiagram_gerbe_eval s
  have hrf : simplicialJoinInr _ _ ≫ gerbeAmbientCone hX m f_u =
      arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by
    rw [hEv.1, gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone, D_f.hq]
  have hrg : simplicialJoinInr _ _ ≫ gerbeAmbientCone hX m g_u =
      arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by
    rw [hEv.2, gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone, D_g.hq]
  have hd₀ := arrowEdgeRightDiagram_gerbe_vertex_zero s
  have hd₁ := arrowEdgeRightDiagram_gerbe_vertex_one s
  have hv_f : rightConeSliceVertex hd₀ hrf = D_f.cotensorApex := by
    have h1 := rightConeSliceVertex_overcategoryAmbientCone (m := m) D_f.q D_f.hq
    apply (simplicialOvercategoryVertexEquiv (SSet.const S)).injective
    apply Subtype.ext
    dsimp only [GerbeBandDescentData.cotensorApex]
    rw [projection_cotensorEvaluation_eq_limitConeApex, ← h1]
    dsimp only [rightConeSliceVertex]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
  have hv_g : rightConeSliceVertex hd₁ hrg = D_g.cotensorApex := by
    have h1 := rightConeSliceVertex_overcategoryAmbientCone (m := m) D_g.q D_g.hq
    apply (simplicialOvercategoryVertexEquiv (SSet.const Y)).injective
    apply Subtype.ext
    dsimp only [GerbeBandDescentData.cotensorApex]
    rw [projection_cotensorEvaluation_eq_limitConeApex, ← h1]
    dsimp only [rightConeSliceVertex]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
  exact homotopyCategoryMap (ArrowsOver.ofSource e)
      (eqToHom (congrArg HomotopyCategory.mk hv_f.symm) ≫
        (rightConeSliceIso hd₀ hrf (isLimitDiagram_gerbeAmbientCone hX m f_u)
          (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])
          hlim₀).hom) ≫
    homMk (rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁) ≫
    homotopyCategoryMap (ArrowsOver.ofTarget e)
      ((rightConeSliceIso hd₁
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])
        hlim₁ hrg (isLimitDiagram_gerbeAmbientCone hX m g_u)).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hv_g))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cotensorOverEdgeOfCone_eq {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    {R₁ R₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR₁ : simplicialJoinInr _ _ ≫ R₁ =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)))
    (hlim₁ : IsLimitDiagram R₁)
    (hlim₁₀ : IsLimitDiagram (R₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (R₁ ≫ arrowEndpoint X 1))
    (hR₂ : simplicialJoinInr _ _ ≫ R₂ =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)))
    (hlim₂ : IsLimitDiagram R₂)
    (hlim₂₀ : IsLimitDiagram (R₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (R₂ ≫ arrowEndpoint X 1)) :
    cotensorOverEdgeOfCone hX m s hR₁ hlim₁₀ hlim₁₁ =
      cotensorOverEdgeOfCone hX m s hR₂ hlim₂₀ hlim₂₁ := by
  dsimp only [cotensorOverEdgeOfCone]
  let e := s.map (unbandedGerbesTarget X (m + 2))
  have hNat := rightConeOverEdgeOfCone_natural
    (show (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm e.edge by
      rw [Category.assoc]; exact SSet.yonedaEquiv_symm_comp s.edge (unbandedGerbesTarget X (m + 2)))
    (arrowEdgeRightDiagram_gerbe_vertex_zero s) (arrowEdgeRightDiagram_gerbe_vertex_one s)
    hR₁ hlim₁ hlim₁₀ hlim₁₁ hR₂ hlim₂ hlim₂₀ hlim₂₁
  rw [← rightConeSliceIso_trans (r₂ := R₂ ≫ arrowEndpoint X 1) _ _ hlim₁₁
      (by rw [← Category.assoc, hR₂]) hlim₂₁ _ (isLimitDiagram_gerbeAmbientCone hX m g_u),
    Category.assoc, homotopyCategoryMap_comp, homotopyCategoryMap_comp,
    ← Category.assoc (homMk _), hNat, Category.assoc]
  simp only [← Category.assoc]
  congr 1; congr 1
  dsimp only [e]
  have h1 := (homotopyCategoryMap_comp (ArrowsOver.ofSource (s.map (unbandedGerbesTarget X (m + 2))))
    (rightConeSliceIso (arrowEdgeRightDiagram_gerbe_vertex_zero s)
      (by rw [gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone,
        (gerbeBandDescentData hX m f_u).hq, (arrowEdgeRightDiagram_gerbe_eval s).1])
      (isLimitDiagram_gerbeAmbientCone hX m f_u)
      (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₁])
      hlim₁₀).hom
    (rightConeSliceIso (arrowEdgeRightDiagram_gerbe_vertex_zero s)
      (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₁])
      hlim₁₀
      (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₂])
      hlim₂₀).hom).symm.trans
    (congrArg (homotopyCategoryMap (ArrowsOver.ofSource (s.map (unbandedGerbesTarget X (m + 2)))))
      (rightConeSliceIso_trans (r₂ := R₁ ≫ arrowEndpoint X 0) _ _
        (isLimitDiagram_gerbeAmbientCone hX m f_u) (by rw [← Category.assoc, hR₁]) hlim₁₀ _ hlim₂₀))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans (homotopyCategoryMap_comp _ _ _).symm)

/-- Canonical cotensor morphism `D_f.cotensorApex ⟶ D_g.cotensorApex` in `h(ArrowsOver e)` induced
by an edge `s : Edge f_u g_u` of `Gerb_{m+2}(X)`. Independent of the auxiliary pointwise limit cone. -/
private def cotensorOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (gerbeBandDescentData hX m f_u).cotensorApex) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (gerbeBandDescentData hX m g_u).cotensorApex) :=
  let h := (exists_arrowEdgeRightCone hX m
    (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2))).choose_spec
  cotensorOverEdgeOfCone hX m s h.1 h.2.2.1 h.2.2.2

private theorem cotensorOverEdge_eq_of_cone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2)))
    (hlim : IsLimitDiagram R)
    (hlim₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1)) :
    cotensorOverEdge hX m s = cotensorOverEdgeOfCone hX m s hR hlim₀ hlim₁ := by
  let h := (exists_arrowEdgeRightCone hX m
    (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X (m + 2))).choose_spec
  exact cotensorOverEdgeOfCone_eq hX m s h.1 h.2.1 h.2.2.1 h.2.2.2 hR hlim hlim₀ hlim₁

set_option maxHeartbeats 400000 in
/-- Identity law for `cotensorOverEdge`: transporting `idArrowOverId` along `Edge.map_id`. -/
private theorem cotensorOverEdge_id {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
    have hId : (Edge.id f_u).map (unbandedGerbesTarget X (m + 2)) = Edge.id S := Edge.map_id _ _
    cotensorOverEdge hX m (Edge.id f_u) =
      hId.symm ▸ homMk (idArrowOverId S (gerbeBandDescentData hX m f_u).cotensorApex) := by
  intro S hMapId
  let D_f := gerbeBandDescentData hX m f_u
  let rf := gerbeAmbientCone hX m f_u
  have hrf : simplicialJoinInr _ _ ≫ rf =
      overcategoryJoinDiagram (SSet.const S)
        (SSet.const (unbandedGerbeSliceVertex f_u) :
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) := by
    rw [simplicialJoinInr_overcategoryAmbientCone, D_f.hq]
  have hsArr_eq : SSet.yonedaEquiv.symm (Edge.id f_u).edge ≫ unbandedGerbesIncl X (m + 2) =
      SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (unbandedGerbeSliceVertex f_u)) := by
    have hconst : SSet.yonedaEquiv.symm (Edge.id f_u).edge = SSet.const f_u := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge]
      have h2 : (SSet.const f_u : (Δ[1] : SSet.{u + 1}) ⟶ _) =
          stdSimplex.σ (0 : Fin 1) ≫ SSet.const f_u := (SSet.comp_const _ _).symm
      rw [h2, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rw [hconst, SSet.const_comp]
    congr 1
    apply (arrowVertexEquiv X).injective
    apply SSet.yonedaEquiv.injective
    change (arrowVertexEdge ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f_u)).edge =
      (arrowVertexEdge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        (unbandedGerbeSliceVertex f_u))).edge
    rw [arrowVertexEdge_overcategoryArrow, unbandedGerbeSliceVertex]
    exact (overVertexEdgeStruct_overcategoryVertex
      (arrowVertexEdge ((unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f_u))).symm
  let R := rf ≫ constArrow X
  have hR_lim_pt (i : Fin 2) : IsLimitDiagram (R ≫ arrowEndpoint X i) := by
    dsimp only [R]
    rw [Category.assoc, constArrow_comp_arrowEndpoint, Category.comp_id]
    exact isLimitDiagram_gerbeAmbientCone hX m f_u
  have hR_lim : IsLimitDiagram R :=
    isLimitDiagram_functor_of_pointwise R fun a ↦ by
      have ha : a = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv a) :=
        (stdSimplex.obj₀Equiv.symm_apply_apply a).symm
      rw [ha, evalAtVertex_eq_arrowEndpoint]
      exact hR_lim_pt (stdSimplex.obj₀Equiv a)
  have hR_base : simplicialJoinInr _ _ ≫ R =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm (Edge.id f_u).edge ≫
        unbandedGerbesIncl X (m + 2)) := by
    rw [hsArr_eq, ← Category.assoc, hrf, overcategoryJoinDiagram_const_eq, arrowEdgeRightDiagram,
      Category.assoc]
    congr 1
    apply uncurry_injective
    dsimp only [constArrow]
    rw [← curry_natural_left, uncurry_curry, uncurry_curry, whiskerLeft_snd]
    have h2 : (SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        (unbandedGerbeSliceVertex f_u)) : (Δ[1] : SSet.{u + 1}) ⟶ _) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫
          SSet.yonedaEquiv.symm ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
            (unbandedGerbeSliceVertex f_u)) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [h2, uncurry_natural_left, ← Category.assoc]
    have h3 : (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
        ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) =
        snd (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h3, Category.assoc]
    have h4 : arrowVertexEquiv X ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        (unbandedGerbeSliceVertex f_u)) =
        SSet.yonedaEquiv.symm (overVertexEdgeStruct S (unbandedGerbeSliceVertex f_u)).edge := by
      apply SSet.yonedaEquiv.injective
      change (arrowVertexEdge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) _)).edge = _
      rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
    exact (congrArg (snd _ _ ≫ ·) h4).symm
  rw [cotensorOverEdge_eq_of_cone hX m (Edge.id f_u) hR_base hR_lim (hR_lim_pt 0) (hR_lim_pt 1)]
  dsimp only [cotensorOverEdgeOfCone]
  have hRefl (i : Fin 2) : R ≫ arrowEndpoint X i = rf := by
    dsimp only [R]; rw [Category.assoc, constArrow_comp_arrowEndpoint, Category.comp_id]
  have hIso0 : ∀ (d : sphereRightCone.{u} m ⟶ X)
      (h0 : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = d)
      (h1 : simplicialJoinInr _ _ ≫ rf = d)
      (hd0 : d.app (op ⦋0⦌) (sphereRightConeVertex m) = S),
      (rightConeSliceIso hd0 h1 (isLimitDiagram_gerbeAmbientCone hX m f_u) h0 (hR_lim_pt 0)).hom =
      eqToHom (congrArg HomotopyCategory.mk (by
        apply (simplicialOvercategoryVertexEquiv (SSet.const S)).injective
        apply Subtype.ext
        dsimp only [rightConeSliceVertex]
        rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
          simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
          coneSliceVertex, Equiv.apply_symm_apply,
          simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
          simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
          coneSliceVertex, Equiv.apply_symm_apply]
        dsimp only
        rw [hRefl 0])) := by
    intro d h0 h1 hd0
    have htr : ∀ (r' : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X)
        (heq : r' = rf) (hr' : simplicialJoinInr _ _ ≫ r' = d) (hl' : IsLimitDiagram r'),
        (rightConeSliceIso hd0 h1 (isLimitDiagram_gerbeAmbientCone hX m f_u) hr' hl').hom =
        eqToHom (congrArg HomotopyCategory.mk (by subst heq; rfl)) := by
      intro r' heq hr' hl'; subst heq
      exact rightConeSliceIso_refl hd0 h1 (isLimitDiagram_gerbeAmbientCone hX m f_u)
    exact htr (R ≫ arrowEndpoint X 0) (hRefl 0) h0 (hR_lim_pt 0)
  have hIso1 : ∀ (d : sphereRightCone.{u} m ⟶ X)
      (h0 : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = d)
      (h1 : simplicialJoinInr _ _ ≫ rf = d)
      (hd1 : d.app (op ⦋0⦌) (sphereRightConeVertex m) = S),
      (rightConeSliceIso hd1 h0 (hR_lim_pt 1) h1 (isLimitDiagram_gerbeAmbientCone hX m f_u)).hom =
      eqToHom (congrArg HomotopyCategory.mk (by
        apply (simplicialOvercategoryVertexEquiv (SSet.const S)).injective
        apply Subtype.ext
        dsimp only [rightConeSliceVertex]
        rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
          simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
          coneSliceVertex, Equiv.apply_symm_apply,
          simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
          simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
          coneSliceVertex, Equiv.apply_symm_apply]
        dsimp only
        rw [hRefl 1])) := by
    intro d h0 h1 hd1
    have htr : ∀ (r' : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X)
        (heq : r' = rf) (hr' : simplicialJoinInr _ _ ≫ r' = d) (hl' : IsLimitDiagram r'),
        (rightConeSliceIso hd1 hr' hl' h1 (isLimitDiagram_gerbeAmbientCone hX m f_u)).hom =
        eqToHom (congrArg HomotopyCategory.mk (by subst heq; rfl)) := by
      intro r' heq hr' hl'; subst heq
      exact rightConeSliceIso_refl hd1 h1 (isLimitDiagram_gerbeAmbientCone hX m f_u)
    exact htr (R ≫ arrowEndpoint X 1) (hRefl 1) h0 (hR_lim_pt 1)
  rw [hIso0, hIso1, eqToHom_trans, eqToHom_trans]
  have hEdgeId := rightConeOverEdgeOfCone_id (m := m) (unbandedGerbeSliceVertex f_u) hrf
  have hFinish : ∀ (e' : Edge S S) (he' : e' = Edge.id S)
      (s' : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (hs' : s' = SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (unbandedGerbeSliceVertex f_u)))
      (hs_t : s' ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e'.edge)
      (hR' : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m s')
      (hd0 : (arrowEdgeRightDiagram m s' ≫ arrowEndpoint X 0).app (op ⦋0⦌) (sphereRightConeVertex m) = S)
      (hd1 : (arrowEdgeRightDiagram m s' ≫ arrowEndpoint X 1).app (op ⦋0⦌) (sphereRightConeVertex m) = S)
      (ha : HomotopyCategory.mk D_f.cotensorApex =
        HomotopyCategory.mk (rightConeSliceVertex hd0 (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by
          rw [← Category.assoc, hR'])))
      (hb : HomotopyCategory.mk (rightConeSliceVertex hd1 (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by
        rw [← Category.assoc, hR'])) = HomotopyCategory.mk D_f.cotensorApex),
      homotopyCategoryMap (ArrowsOver.ofSource e') (eqToHom ha) ≫
        homMk (rightConeOverEdgeOfCone hs_t hR' hd0 hd1) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e') (eqToHom hb) =
      he'.symm ▸ homMk (idArrowOverId S D_f.cotensorApex) := by
    intro e' he' s' hs' hs_t hR' hd0 hd1 ha hb
    subst he' hs'
    have hEq2 : ∀ {a b c : (sliceAt X S) _⦋0⦌} (hca : c = a) (hbc : b = c)
        (f : Edge ((ArrowsOver.ofSource (Edge.id S)).app (op ⦋0⦌) a)
          ((ArrowsOver.ofTarget (Edge.id S)).app (op ⦋0⦌) b))
        (hf : f.edge = (idArrowOverId S a).edge),
        homotopyCategoryMap (ArrowsOver.ofSource (Edge.id S)) (eqToHom (congrArg HomotopyCategory.mk hca)) ≫
          homMk f ≫
          homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id S)) (eqToHom (congrArg HomotopyCategory.mk hbc)) =
        homMk (idArrowOverId S c) := by
      intro a b c hca hbc f hf
      subst hca hbc
      simp only [eqToHom_refl, homotopyCategoryMap_id_law, Category.id_comp, Category.comp_id]
      exact congrArg homMk (Edge.ext hf)
    have ha' : D_f.cotensorApex = rightConeSliceVertex hd0 (by rw [← Category.assoc, hR']) :=
      congrArg HomotopyCategory.objEquiv ha
    have hb' : rightConeSliceVertex hd1 (by rw [← Category.assoc, hR']) = D_f.cotensorApex :=
      congrArg HomotopyCategory.objEquiv hb
    exact hEq2 ha' hb' _ hEdgeId
  exact hFinish _ hMapId _ hsArr_eq _ hR_base _ _ _ _

private theorem rightConeSliceIso_cancel {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {Z : X _⦋0⦌} {d₁ d₂ : sphereRightCone.{u} m ⟶ X} (hdEq : d₁ = d₂)
    (hZ₁ : d₁.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    (hZ₂ : d₂.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    {r₁ r₂ r₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d₁) (hl₁ : IsLimitDiagram r₁)
    (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d₂) (hl₂ : IsLimitDiagram r₂)
    (hr₀₁ : simplicialJoinInr _ _ ≫ r₀ = d₁) (hr₀₂ : simplicialJoinInr _ _ ≫ r₀ = d₂)
    (hl₀ : IsLimitDiagram r₀) (hrEq : r₁ = r₂)
    (hvEq : rightConeSliceVertex hZ₁ hr₁ = rightConeSliceVertex hZ₂ hr₂)
    {c : (sliceAt X Z) _⦋0⦌}
    (hc₁ : rightConeSliceVertex hZ₁ hr₀₁ = c) (hc₂ : rightConeSliceVertex hZ₂ hr₀₂ = c) :
    ((rightConeSliceIso hZ₁ hr₁ hl₁ hr₀₁ hl₀).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hc₁)) ≫
      eqToHom (congrArg HomotopyCategory.mk hc₂.symm) ≫
      (rightConeSliceIso hZ₂ hr₀₂ hl₀ hr₂ hl₂).hom =
    eqToHom (congrArg HomotopyCategory.mk hvEq) := by
  subst hdEq hrEq hc₁
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp,
    rightConeSliceIso_trans hZ₁ hr₁ hl₁ hr₀₁ hl₀ hr₁ hl₁, rightConeSliceIso_refl]

private theorem rightConeSliceIso_match_left {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {Z : X _⦋0⦌} {d₁ d₂ : sphereRightCone.{u} m ⟶ X} (hdEq : d₁ = d₂)
    (hZ₁ : d₁.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    (hZ₂ : d₂.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    {r₁ r₂ r₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d₁) (hl₁ : IsLimitDiagram r₁)
    (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d₂) (hl₂ : IsLimitDiagram r₂)
    (hr₀₁ : simplicialJoinInr _ _ ≫ r₀ = d₁) (hr₀₂ : simplicialJoinInr _ _ ≫ r₀ = d₂)
    (hl₀ : IsLimitDiagram r₀) (hrEq : r₁ = r₂)
    (hvEq : rightConeSliceVertex hZ₁ hr₁ = rightConeSliceVertex hZ₂ hr₂)
    {c : (sliceAt X Z) _⦋0⦌}
    (hc₁ : rightConeSliceVertex hZ₁ hr₀₁ = c) (hc₂ : rightConeSliceVertex hZ₂ hr₀₂ = c) :
    eqToHom (congrArg HomotopyCategory.mk hc₁.symm) ≫
      (rightConeSliceIso hZ₁ hr₀₁ hl₀ hr₁ hl₁).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hvEq) =
    eqToHom (congrArg HomotopyCategory.mk hc₂.symm) ≫
      (rightConeSliceIso hZ₂ hr₀₂ hl₀ hr₂ hl₂).hom := by
  subst hdEq hrEq hc₁
  simp

private theorem rightConeSliceIso_match_right {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {Z : X _⦋0⦌} {d₁ d₂ : sphereRightCone.{u} m ⟶ X} (hdEq : d₁ = d₂)
    (hZ₁ : d₁.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    (hZ₂ : d₂.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    {r₁ r₂ r₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d₁) (hl₁ : IsLimitDiagram r₁)
    (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d₂) (hl₂ : IsLimitDiagram r₂)
    (hr₀₁ : simplicialJoinInr _ _ ≫ r₀ = d₁) (hr₀₂ : simplicialJoinInr _ _ ≫ r₀ = d₂)
    (hl₀ : IsLimitDiagram r₀) (hrEq : r₁ = r₂)
    (hvEq : rightConeSliceVertex hZ₁ hr₁ = rightConeSliceVertex hZ₂ hr₂)
    {c : (sliceAt X Z) _⦋0⦌}
    (hc₁ : rightConeSliceVertex hZ₁ hr₀₁ = c) (hc₂ : rightConeSliceVertex hZ₂ hr₀₂ = c) :
    eqToHom (congrArg HomotopyCategory.mk hvEq.symm) ≫
      (rightConeSliceIso hZ₁ hr₁ hl₁ hr₀₁ hl₀).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hc₁) =
    (rightConeSliceIso hZ₂ hr₂ hl₂ hr₀₂ hl₀).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hc₂) := by
  subst hdEq hrEq hc₁
  simp

private theorem rightConeSliceVertex_eq {X : SSet.{u + 1}} {m : ℕ}
    {Z : X _⦋0⦌} {d₁ d₂ : sphereRightCone.{u} m ⟶ X} (hdEq : d₁ = d₂)
    (hZ₁ : d₁.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    (hZ₂ : d₂.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    {r₁ r₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d₁) (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d₂)
    (hrEq : r₁ = r₂) :
    rightConeSliceVertex hZ₁ hr₁ = rightConeSliceVertex hZ₂ hr₂ := by
  subst hdEq hrEq; rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Composition law for `cotensorOverEdge` in `h(ArrowsOverTriangle αBase)`. -/
private theorem cotensorOverEdge_comp {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f₀ f₁ f₂ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    {s₁ : Edge f₀ f₁} {s₂ : Edge f₁ f₂} {s₁₂ : Edge f₀ f₂}
    (α : Edge.CompStruct s₁ s₂ s₁₂) :
    let αBase := α.map (unbandedGerbesTarget X (m + 2))
    ArrowsOverTriangle.map₀₁ αBase (cotensorOverEdge hX m s₁) ≫
        ArrowsOverTriangle.map₁₂ αBase (cotensorOverEdge hX m s₂) =
      ArrowsOverTriangle.map₀₂ αBase (cotensorOverEdge hX m s₁₂) := by
  intro αBase
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    SSet.yonedaEquiv.symm α.simplex ≫ unbandedGerbesIncl X (m + 2)
  have hσ_tgt : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm αBase.simplex := by
    dsimp only [σ, αBase]
    rw [Category.assoc]
    exact SSet.yonedaEquiv_symm_comp α.simplex (unbandedGerbesTarget X (m + 2))
  obtain ⟨R, hR, hRfaces⟩ := exists_triangleRightCone hX m σ
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2) := by
    dsimp only [σ]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, α.d₂]
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2) := by
    dsimp only [σ]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, α.d₀]
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2) := by
    dsimp only [σ]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, α.d₁]
  have hRface (k : Fin 3) : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X k) =
      arrowEdgeRightDiagram m (stdSimplex.δ k ≫ σ) := by
    rw [← Category.assoc, hR, Category.assoc, arrowEdgeRightDiagram]
    congr 1
  have hR₂ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 2) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2)) := by
    rw [← hδ₂]; exact hRface 2
  have hR₀ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 0) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2)) := by
    rw [← hδ₀]; exact hRface 0
  have hR₁ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 1) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2)) := by
    rw [← hδ₁]; exact hRface 1
  rw [cotensorOverEdge_eq_of_cone hX m s₁ hR₂ (hRfaces 2).1 (hRfaces 2).2.1 (hRfaces 2).2.2,
    cotensorOverEdge_eq_of_cone hX m s₂ hR₀ (hRfaces 0).1 (hRfaces 0).2.1 (hRfaces 0).2.2,
    cotensorOverEdge_eq_of_cone hX m s₁₂ hR₁ (hRfaces 1).1 (hRfaces 1).2.1 (hRfaces 1).2.2]
  dsimp only [cotensorOverEdgeOfCone]
  rw [ArrowsOverTriangle.map₀₁_comp_ofSource, ArrowsOverTriangle.map₀₁_comp_ofTarget,
    ArrowsOverTriangle.map₁₂_comp_ofSource, ArrowsOverTriangle.map₁₂_comp_ofTarget,
    ArrowsOverTriangle.map₀₂_comp_ofSource, ArrowsOverTriangle.map₀₂_comp_ofTarget]
  have hCompRaw := rightConeOverEdgeOfCone_comp αBase σ hσ_tgt R hR
    (by rw [hδ₂]; exact arrowEdgeRightDiagram_gerbe_vertex_zero s₁)
    (by rw [hδ₂]; exact arrowEdgeRightDiagram_gerbe_vertex_one s₁)
    (by rw [hδ₀]; exact arrowEdgeRightDiagram_gerbe_vertex_one s₂)
  have hEdgeEq : ∀ {a b : X _⦋0⦌} {e : Edge a b}
      {sA sB : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X} (hsAB : sA = sB)
      (htA : sA ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
      (htB : sB ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
      {R' : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj X}
      (hRA : simplicialJoinInr _ _ ≫ R' = arrowEdgeRightDiagram m sA)
      (hRB : simplicialJoinInr _ _ ≫ R' = arrowEdgeRightDiagram m sB)
      (h0A : (arrowEdgeRightDiagram m sA ≫ arrowEndpoint X 0).app (op ⦋0⦌) (sphereRightConeVertex m) = a)
      (h0B : (arrowEdgeRightDiagram m sB ≫ arrowEndpoint X 0).app (op ⦋0⦌) (sphereRightConeVertex m) = a)
      (h1A : (arrowEdgeRightDiagram m sA ≫ arrowEndpoint X 1).app (op ⦋0⦌) (sphereRightConeVertex m) = b)
      (h1B : (arrowEdgeRightDiagram m sB ≫ arrowEndpoint X 1).app (op ⦋0⦌) (sphereRightConeVertex m) = b),
      homMk (rightConeOverEdgeOfCone htA hRA h0A h1A) =
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) v))
          (by subst hsAB; rfl)) ≫
        homMk (rightConeOverEdgeOfCone htB hRB h0B h1B) ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌) v))
          (by subst hsAB; rfl)) := by
    intro a b e sA sB hsAB htA htB R' hRA hRB h0A h0B h1A h1B
    subst hsAB
    simp
  have hMapEqToHom : ∀ {A B : SSet.{u + 1}} (F : A ⟶ B) {x y : A _⦋0⦌}
      (h : HomotopyCategory.mk x = HomotopyCategory.mk y),
      homotopyCategoryMap F (eqToHom h) =
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) v))
          (congrArg HomotopyCategory.objEquiv h)) := by
    intro A B F x y h
    have h' : x = y := congrArg HomotopyCategory.objEquiv h
    subst h'
    exact homotopyCategoryMap_id_law F x
  have hEnd0 : arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
      arrowEndpoint X 0 =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
      arrowEndpoint X 0 :=
    (arrowEdgeRightDiagram_gerbe_eval s₁).1.trans (arrowEdgeRightDiagram_gerbe_eval s₁₂).1.symm
  have hEnd1 : arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
      arrowEndpoint X 1 =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
      arrowEndpoint X 0 :=
    (arrowEdgeRightDiagram_gerbe_eval s₁).2.trans (arrowEdgeRightDiagram_gerbe_eval s₂).1.symm
  have hEnd2 : arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
      arrowEndpoint X 1 =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
      arrowEndpoint X 1 :=
    (arrowEdgeRightDiagram_gerbe_eval s₂).2.trans (arrowEdgeRightDiagram_gerbe_eval s₁₂).2.symm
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
  have hs1_tgt : (SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm (s₁.map (unbandedGerbesTarget X (m + 2))).edge := by
    rw [Category.assoc]; exact SSet.yonedaEquiv_symm_comp s₁.edge (unbandedGerbesTarget X (m + 2))
  have hs2_tgt : (SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm (s₂.map (unbandedGerbesTarget X (m + 2))).edge := by
    rw [Category.assoc]; exact SSet.yonedaEquiv_symm_comp s₂.edge (unbandedGerbesTarget X (m + 2))
  have hs12_tgt : (SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm (s₁₂.map (unbandedGerbesTarget X (m + 2))).edge := by
    rw [Category.assoc]; exact SSet.yonedaEquiv_symm_comp s₁₂.edge (unbandedGerbesTarget X (m + 2))
  have hr20 : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 2) ≫ arrowEndpoint X 0) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 0 := by
    rw [← Category.assoc, hR₂]
  have hr21 : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 2) ≫ arrowEndpoint X 1) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 1 := by
    rw [← Category.assoc, hR₂]
  have hr00 : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 0) ≫ arrowEndpoint X 0) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 0 := by
    rw [← Category.assoc, hR₀]
  have hr01 : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 0) ≫ arrowEndpoint X 1) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 1 := by
    rw [← Category.assoc, hR₀]
  have hr10 : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 1) ≫ arrowEndpoint X 0) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 0 := by
    rw [← Category.assoc, hR₁]
  have hr11 : simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X 1) ≫ arrowEndpoint X 1) =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫ arrowEndpoint X 1 := by
    rw [← Category.assoc, hR₁]
  have hv0 : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_zero s₁) hr20 =
      rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_zero s₁₂) hr10 :=
    rightConeSliceVertex_eq hEnd0 _ _ hr20 hr10 hR0eq
  have hv1 : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₁) hr21 =
      rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_zero s₂) hr00 :=
    rightConeSliceVertex_eq hEnd1 _ _ hr21 hr00 hR1eq
  have hv2 : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₂) hr01 =
      rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₁₂) hr11 :=
    rightConeSliceVertex_eq hEnd2 _ _ hr01 hr11 hR2eq
  let u₀₁ := ArrowsOverTriangle.map₀₁ αBase (homMk (rightConeOverEdgeOfCone hs1_tgt hR₂
    (arrowEdgeRightDiagram_gerbe_vertex_zero s₁) (arrowEdgeRightDiagram_gerbe_vertex_one s₁)))
  let u₁₂ := ArrowsOverTriangle.map₁₂ αBase (homMk (rightConeOverEdgeOfCone hs2_tgt hR₀
    (arrowEdgeRightDiagram_gerbe_vertex_zero s₂) (arrowEdgeRightDiagram_gerbe_vertex_one s₂)))
  let u₀₂ := ArrowsOverTriangle.map₀₂ αBase (homMk (rightConeOverEdgeOfCone hs12_tgt hR₁
    (arrowEdgeRightDiagram_gerbe_vertex_zero s₁₂) (arrowEdgeRightDiagram_gerbe_vertex_one s₁₂)))
  have hTri :
      u₀₁ ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₁ αBase).app (op ⦋0⦌) v)) hv1) ≫
        u₁₂ =
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₀ αBase).app (op ⦋0⦌) v)) hv0) ≫
        u₀₂ ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₂ αBase).app (op ⦋0⦌) v)) hv2.symm) := by
    dsimp only [u₀₁, u₁₂, u₀₂]
    have ht2' : (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
        SSet.yonedaEquiv.symm (s₁.map (unbandedGerbesTarget X (m + 2))).edge := by
      rw [Category.assoc, hσ_tgt, ArrowsOverTriangle.δ₂_comp_simplex αBase]
    have ht0' : (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
        SSet.yonedaEquiv.symm (s₂.map (unbandedGerbesTarget X (m + 2))).edge := by
      rw [Category.assoc, hσ_tgt, ArrowsOverTriangle.δ₀_comp_simplex αBase]
    have ht1' : (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
        SSet.yonedaEquiv.symm (s₁₂.map (unbandedGerbesTarget X (m + 2))).edge := by
      rw [Category.assoc, hσ_tgt, ArrowsOverTriangle.δ₁_comp_simplex αBase]
    have h0_2' : (arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀ := by
      rw [hδ₂]; exact arrowEdgeRightDiagram_gerbe_vertex_zero s₁
    have h1_2' : (arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₁ := by
      rw [hδ₂]; exact arrowEdgeRightDiagram_gerbe_vertex_one s₁
    have h0_0' : (arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₁ := by
      rw [hδ₀]; exact arrowEdgeRightDiagram_gerbe_vertex_zero s₂
    have h1_0' : (arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₂ := by
      rw [hδ₀]; exact arrowEdgeRightDiagram_gerbe_vertex_one s₂
    have h0_1' : (arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀ := by
      rw [hδ₁]; exact arrowEdgeRightDiagram_gerbe_vertex_zero s₁₂
    have h1_1' : (arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₂ := by
      rw [hδ₁]; exact arrowEdgeRightDiagram_gerbe_vertex_one s₁₂
    rw [hEdgeEq hδ₂.symm hs1_tgt ht2' hR₂ (hRface 2) _ h0_2' _ h1_2',
      hEdgeEq hδ₀.symm hs2_tgt ht0' hR₀ (hRface 0) _ h0_0' _ h1_0',
      hEdgeEq hδ₁.symm hs12_tgt ht1' hR₁ (hRface 1) _ h0_1' _ h1_1']
    simp only [ArrowsOverTriangle.map₀₁, ArrowsOverTriangle.map₁₂, ArrowsOverTriangle.map₀₂,
      homotopyCategoryMap_comp, hMapEqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hCompRaw ⊢
    have hEqConj : ∀ {a a' b b' : (ArrowsOverTriangle αBase).HomotopyCategory}
        (ha : a' = a) (hb : b = b') {f g : a ⟶ b}, f = g →
        eqToHom ha ≫ f ≫ eqToHom hb = eqToHom ha ≫ g ≫ eqToHom hb := by
      intro _ _ _ _ _ _ _ _ h; subst h; rfl
    have hCon := hEqConj
      (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₀ αBase).app (op ⦋0⦌) v))
        (rightConeSliceVertex_eq (by rw [hδ₂]) (arrowEdgeRightDiagram_gerbe_vertex_zero s₁) h0_2'
          hr20 (by rw [← Category.assoc, hRface 2]) rfl))
      (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₂ αBase).app (op ⦋0⦌) v))
        (rightConeSliceVertex_eq (by rw [hδ₀]) h1_0' (arrowEdgeRightDiagram_gerbe_vertex_one s₂)
          (by rw [← Category.assoc, hRface 0]) hr01 rfl))
      hCompRaw
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hCon
  let hrf1_1 : simplicialJoinInr _ _ ≫ gerbeAmbientCone hX m f₁ =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
        arrowEndpoint X 1 := by
    rw [gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone,
      (gerbeBandDescentData hX m f₁).hq, (arrowEdgeRightDiagram_gerbe_eval s₁).2]
  let hrf1_2 : simplicialJoinInr _ _ ≫ gerbeAmbientCone hX m f₁ =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
        arrowEndpoint X 0 := by
    rw [gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone,
      (gerbeBandDescentData hX m f₁).hq, (arrowEdgeRightDiagram_gerbe_eval s₂).1]
  have hc1_1 : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₁) hrf1_1 =
      (gerbeBandDescentData hX m f₁).cotensorApex := by
    have h1 := rightConeSliceVertex_overcategoryAmbientCone (m := m)
      (gerbeBandDescentData hX m f₁).q (gerbeBandDescentData hX m f₁).hq
    exact (rightConeSliceVertex_eq (arrowEdgeRightDiagram_gerbe_eval s₁).2 _ _ _ _ rfl).trans
      (h1.trans (projection_cotensorEvaluation_eq_limitConeApex
        (gerbeBandDescentData hX m f₁).q (gerbeBandDescentData hX m f₁).hq
        (boundaryLastVertex (m + 2))).symm)
  have hc1_2 : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_zero s₂) hrf1_2 =
      (gerbeBandDescentData hX m f₁).cotensorApex := by
    have h1 := rightConeSliceVertex_overcategoryAmbientCone (m := m)
      (gerbeBandDescentData hX m f₁).q (gerbeBandDescentData hX m f₁).hq
    exact (rightConeSliceVertex_eq (arrowEdgeRightDiagram_gerbe_eval s₂).1 _ _ _ _ rfl).trans
      (h1.trans (projection_cotensorEvaluation_eq_limitConeApex
        (gerbeBandDescentData hX m f₁).q (gerbeBandDescentData hX m f₁).hq
        (boundaryLastVertex (m + 2))).symm)
  simp only [Category.assoc]
  rw [← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₁ αBase) _),
    ← homotopyCategoryMap_comp,
    rightConeSliceIso_cancel hEnd1 (arrowEdgeRightDiagram_gerbe_vertex_one s₁)
      (arrowEdgeRightDiagram_gerbe_vertex_zero s₂) hr21 (hRfaces 2).2.2 hr00 (hRfaces 0).2.1
      hrf1_1 hrf1_2 (isLimitDiagram_gerbeAmbientCone hX m f₁) hR1eq hv1 hc1_1 hc1_2,
    hMapEqToHom]
  let hrf0_1 : simplicialJoinInr _ _ ≫ gerbeAmbientCone hX m f₀ =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
        arrowEndpoint X 0 := by
    rw [gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone,
      (gerbeBandDescentData hX m f₀).hq, (arrowEdgeRightDiagram_gerbe_eval s₁).1]
  let hrf0_12 : simplicialJoinInr _ _ ≫ gerbeAmbientCone hX m f₀ =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
        arrowEndpoint X 0 := by
    rw [gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone,
      (gerbeBandDescentData hX m f₀).hq, (arrowEdgeRightDiagram_gerbe_eval s₁₂).1]
  let hrf2_2 : simplicialJoinInr _ _ ≫ gerbeAmbientCone hX m f₂ =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
        arrowEndpoint X 1 := by
    rw [gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone,
      (gerbeBandDescentData hX m f₂).hq, (arrowEdgeRightDiagram_gerbe_eval s₂).2]
  let hrf2_12 : simplicialJoinInr _ _ ≫ gerbeAmbientCone hX m f₂ =
      arrowEdgeRightDiagram m (SSet.yonedaEquiv.symm s₁₂.edge ≫ unbandedGerbesIncl X (m + 2)) ≫
        arrowEndpoint X 1 := by
    rw [gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone,
      (gerbeBandDescentData hX m f₂).hq, (arrowEdgeRightDiagram_gerbe_eval s₁₂).2]
  have hTail : ∀ {p₁ : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₂) hrf2_2 =
        (gerbeBandDescentData hX m f₂).cotensorApex}
      (p₂ : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₁₂) hrf2_12 =
        (gerbeBandDescentData hX m f₂).cotensorApex),
      (rightConeSliceIso (arrowEdgeRightDiagram_gerbe_vertex_one s₂) hr01 (hRfaces 0).2.2
        hrf2_2 (isLimitDiagram_gerbeAmbientCone hX m f₂)).hom ≫
      eqToHom (congrArg HomotopyCategory.mk p₁) =
      eqToHom (congrArg HomotopyCategory.mk hv2) ≫
        (rightConeSliceIso (arrowEdgeRightDiagram_gerbe_vertex_one s₁₂) hr11 (hRfaces 1).2.2
          hrf2_12 (isLimitDiagram_gerbeAmbientCone hX m f₂)).hom ≫
        eqToHom (congrArg HomotopyCategory.mk p₂) := by
    intro p₁ p₂
    have h1 := rightConeSliceIso_match_right hEnd2 _ _ hr01 (hRfaces 0).2.2 hr11 (hRfaces 1).2.2 _ _
      (isLimitDiagram_gerbeAmbientCone hX m f₂) hR2eq hv2 p₁ p₂
    have h2 := congrArg (eqToHom (congrArg HomotopyCategory.mk hv2) ≫ ·) h1
    simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] using h2
  have hHead : ∀ {p₁ : (gerbeBandDescentData hX m f₀).cotensorApex =
        rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_zero s₁) hrf0_1}
      (p₂ : (gerbeBandDescentData hX m f₀).cotensorApex =
        rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_zero s₁₂) hrf0_12),
      homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ αBase)
        (eqToHom (congrArg HomotopyCategory.mk p₁) ≫
          (rightConeSliceIso (arrowEdgeRightDiagram_gerbe_vertex_zero s₁) hrf0_1
            (isLimitDiagram_gerbeAmbientCone hX m f₀) hr20 (hRfaces 2).2.1).hom) ≫
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₀ αBase).app (op ⦋0⦌) v)) hv0) =
      homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ αBase)
        (eqToHom (congrArg HomotopyCategory.mk p₂) ≫
          (rightConeSliceIso (arrowEdgeRightDiagram_gerbe_vertex_zero s₁₂) hrf0_12
            (isLimitDiagram_gerbeAmbientCone hX m f₀) hr10 (hRfaces 1).2.1).hom) := by
    intro p₁ p₂
    rw [← hMapEqToHom _ (congrArg HomotopyCategory.mk hv0), ← homotopyCategoryMap_comp]
    exact congrArg (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ αBase))
      ((Category.assoc _ _ _).trans
        (rightConeSliceIso_match_left hEnd0 _ _ hr20 (hRfaces 2).2.1 hr10 (hRfaces 1).2.1 _ _
          (isLimitDiagram_gerbeAmbientCone hX m f₀) hR0eq hv0 p₁.symm p₂.symm))
  have hTailCancel : ∀ (w₂' : HomotopyCategory.mk (rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₁₂) hr11) ⟶
        HomotopyCategory.mk (gerbeBandDescentData hX m f₂).cotensorApex),
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₂ αBase).app (op ⦋0⦌) v)) hv2.symm) ≫
        homotopyCategoryMap (ArrowsOverTriangle.ofVertex₂ αBase)
          (eqToHom (congrArg HomotopyCategory.mk hv2) ≫ w₂') =
      homotopyCategoryMap (ArrowsOverTriangle.ofVertex₂ αBase) w₂' := by
    intro w₂'
    rw [← hMapEqToHom _ (congrArg HomotopyCategory.mk hv2.symm), ← homotopyCategoryMap_comp,
      ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hMid' : ∀ (w₂' : HomotopyCategory.mk (rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₁₂) hr11) ⟶
        HomotopyCategory.mk (gerbeBandDescentData hX m f₂).cotensorApex),
      u₀₁ ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₁ αBase).app (op ⦋0⦌) v)) hv1) ≫
        u₁₂ ≫
        homotopyCategoryMap (ArrowsOverTriangle.ofVertex₂ αBase)
          (eqToHom (congrArg HomotopyCategory.mk hv2) ≫ w₂') =
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₀ αBase).app (op ⦋0⦌) v)) hv0) ≫
        u₀₂ ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₂ αBase).app (op ⦋0⦌) v)) hv2.symm) ≫
        homotopyCategoryMap (ArrowsOverTriangle.ofVertex₂ αBase)
          (eqToHom (congrArg HomotopyCategory.mk hv2) ≫ w₂') := by
    intro w₂'
    simp only [← Category.assoc]
    congr 1
    simpa only [Category.assoc] using hTri
  have hp2_2 : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₂) hrf2_2 =
      (gerbeBandDescentData hX m f₂).cotensorApex := by
    have h1 := rightConeSliceVertex_overcategoryAmbientCone (m := m)
      (gerbeBandDescentData hX m f₂).q (gerbeBandDescentData hX m f₂).hq
    exact (rightConeSliceVertex_eq (arrowEdgeRightDiagram_gerbe_eval s₂).2 _ _ _ _ rfl).trans
      (h1.trans (projection_cotensorEvaluation_eq_limitConeApex
        (gerbeBandDescentData hX m f₂).q (gerbeBandDescentData hX m f₂).hq
        (boundaryLastVertex (m + 2))).symm)
  have hp2 : rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_one s₁₂) hrf2_12 =
      (gerbeBandDescentData hX m f₂).cotensorApex := by
    have h1 := rightConeSliceVertex_overcategoryAmbientCone (m := m)
      (gerbeBandDescentData hX m f₂).q (gerbeBandDescentData hX m f₂).hq
    exact (rightConeSliceVertex_eq (arrowEdgeRightDiagram_gerbe_eval s₁₂).2 _ _ _ _ rfl).trans
      (h1.trans (projection_cotensorEvaluation_eq_limitConeApex
        (gerbeBandDescentData hX m f₂).q (gerbeBandDescentData hX m f₂).hq
        (boundaryLastVertex (m + 2))).symm)
  have hp0_1 : (gerbeBandDescentData hX m f₀).cotensorApex =
      rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_zero s₁) hrf0_1 := by
    have h1 := rightConeSliceVertex_overcategoryAmbientCone (m := m)
      (gerbeBandDescentData hX m f₀).q (gerbeBandDescentData hX m f₀).hq
    exact (projection_cotensorEvaluation_eq_limitConeApex
        (gerbeBandDescentData hX m f₀).q (gerbeBandDescentData hX m f₀).hq
        (boundaryLastVertex (m + 2))).trans
      (h1.symm.trans (rightConeSliceVertex_eq (arrowEdgeRightDiagram_gerbe_eval s₁).1 _ _ _ _ rfl).symm)
  have hp0 : (gerbeBandDescentData hX m f₀).cotensorApex =
      rightConeSliceVertex (arrowEdgeRightDiagram_gerbe_vertex_zero s₁₂) hrf0_12 := by
    have h1 := rightConeSliceVertex_overcategoryAmbientCone (m := m)
      (gerbeBandDescentData hX m f₀).q (gerbeBandDescentData hX m f₀).hq
    exact (projection_cotensorEvaluation_eq_limitConeApex
        (gerbeBandDescentData hX m f₀).q (gerbeBandDescentData hX m f₀).hq
        (boundaryLastVertex (m + 2))).trans
      (h1.symm.trans (rightConeSliceVertex_eq (arrowEdgeRightDiagram_gerbe_eval s₁₂).1 _ _ _ _ rfl).symm)
  rw [hTail (p₁ := hp2_2) hp2, hMid', ← Category.assoc, hHead (p₁ := hp0_1) hp0, hTailCancel]

/-- Existence and uniqueness of the induced morphism on descended bands
`D_f.band.sliceVertex ⟶ D_g.band.sliceVertex` in `h(ArrowsOver e)` factoring `cotensorOverEdge hX m s`
through the total `0`-truncations. -/
private theorem existsUnique_bandOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    let D_f := gerbeBandDescentData hX m f_u
    let D_g := gerbeBandDescentData hX m g_u
    ∃! β : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) D_f.band.sliceVertex) ⟶
        HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌) D_g.band.sliceVertex),
      homotopyCategoryMap (ArrowsOver.ofSource e) (homMk D_f.totalTruncationEdge) ≫ β =
        cotensorOverEdge hX m s ≫
          homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk D_g.totalTruncationEdge) := by
  intro e D_f D_g
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g_u
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e
  have hB (w : (sliceAt X S) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk w ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex) ↦
          homotopyCategoryMap (ArrowsOver.ofSource e) χ ≫ homMk (P.overEdge D_g.band.sliceVertex) :=
    (ArrowsOver.bijective_comp (P.overEdge D_g.band.sliceVertex)
      (P.isCartesianEdge_overEdge D_g.band.sliceVertex)
      (ArrowsOver.ofSource_app_toInterval e _ _)).comp
      (ArrowsOver.bijective_map_ofSource w (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex))
  have hTrunc : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) D_g.band.sliceVertex) :=
    isTruncatedObject_functor P D_g.band.isTruncatedObject_sliceVertex
  have hLoc := ((isLocalizationMorphism_zero_iff_bijective _).1
    D_f.isLocalizationMorphism_totalTruncationEdge).2 _ hTrunc
  let targetHom := P.factorOverEdge (cotensorOverEdge hX m s ≫
    homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk D_g.totalTruncationEdge))
  obtain ⟨φ, hφ⟩ := hLoc.2 targetHom
  refine ⟨homotopyCategoryMap (ArrowsOver.ofSource e) φ ≫ homMk (P.overEdge D_g.band.sliceVertex),
    ?_, ?_⟩
  · dsimp only
    dsimp only at hφ
    rw [← Category.assoc, ← homotopyCategoryMap_comp, hφ]
    exact P.factorOverEdge_spec _
  · intro β hβ
    obtain ⟨ψ, rfl⟩ := (hB D_f.band.sliceVertex).2 β
    have hstep : homotopyCategoryMap (ArrowsOver.ofSource e)
        (homMk D_f.totalTruncationEdge ≫ ψ) ≫ homMk (P.overEdge D_g.band.sliceVertex) =
        homotopyCategoryMap (ArrowsOver.ofSource e) targetHom ≫
          homMk (P.overEdge D_g.band.sliceVertex) := by
      rw [homotopyCategoryMap_comp, Category.assoc, hβ, P.factorOverEdge_spec]
    have hEq : homMk D_f.totalTruncationEdge ≫ ψ = homMk D_f.totalTruncationEdge ≫ φ :=
      ((hB D_f.cotensorApex).1 hstep).trans hφ.symm
    rw [hLoc.1 hEq]

/-- The canonical induced morphism `D_f.band.sliceVertex ⟶ D_g.band.sliceVertex` in
`h(ArrowsOver e)` along an edge `s : Edge f_u g_u` of `Gerb_{m+2}(X)`. -/
private def bandOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (gerbeBandDescentData hX m f_u).band.sliceVertex) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (gerbeBandDescentData hX m g_u).band.sliceVertex) :=
  (existsUnique_bandOverEdge hX m s).choose

private theorem bandOverEdge_spec {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    let e := s.map (unbandedGerbesTarget X (m + 2))
    let D_f := gerbeBandDescentData hX m f_u
    let D_g := gerbeBandDescentData hX m g_u
    homotopyCategoryMap (ArrowsOver.ofSource e) (homMk D_f.totalTruncationEdge) ≫
        bandOverEdge hX m s =
      cotensorOverEdge hX m s ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e) (homMk D_g.totalTruncationEdge) :=
  (existsUnique_bandOverEdge hX m s).choose_spec.1

private theorem bandOverEdge_unique {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f_u g_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    {β : HomotopyCategory.mk ((ArrowsOver.ofSource (s.map (unbandedGerbesTarget X (m + 2)))).app (op ⦋0⦌)
        (gerbeBandDescentData hX m f_u).band.sliceVertex) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget (s.map (unbandedGerbesTarget X (m + 2)))).app (op ⦋0⦌)
        (gerbeBandDescentData hX m g_u).band.sliceVertex)}
    (hβ : homotopyCategoryMap (ArrowsOver.ofSource (s.map (unbandedGerbesTarget X (m + 2))))
          (homMk (gerbeBandDescentData hX m f_u).totalTruncationEdge) ≫ β =
        cotensorOverEdge hX m s ≫
          homotopyCategoryMap (ArrowsOver.ofTarget (s.map (unbandedGerbesTarget X (m + 2))))
            (homMk (gerbeBandDescentData hX m g_u).totalTruncationEdge)) :
    β = bandOverEdge hX m s :=
  (existsUnique_bandOverEdge hX m s).choose_spec.2 β hβ

/-- Identity law for `bandOverEdge`. -/
private theorem bandOverEdge_id {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
    have hId : (Edge.id f_u).map (unbandedGerbesTarget X (m + 2)) = Edge.id S := Edge.map_id _ _
    bandOverEdge hX m (Edge.id f_u) =
      hId.symm ▸ homMk (idArrowOverId S (gerbeBandDescentData hX m f_u).band.sliceVertex) := by
  intro S hMapId
  symm
  apply bandOverEdge_unique
  rw [cotensorOverEdge_id]
  have hNat : ∀ (e' : Edge S S) (he' : e' = Edge.id S),
      homotopyCategoryMap (ArrowsOver.ofSource e')
          (homMk (gerbeBandDescentData hX m f_u).totalTruncationEdge) ≫
        (he'.symm ▸ homMk (idArrowOverId S (gerbeBandDescentData hX m f_u).band.sliceVertex)) =
      (he'.symm ▸ homMk (idArrowOverId S (gerbeBandDescentData hX m f_u).cotensorApex)) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e')
          (homMk (gerbeBandDescentData hX m f_u).totalTruncationEdge) := by
    intro e' he'
    subst he'
    exact homMk_idArrowOverId_naturality S
      (homMk (gerbeBandDescentData hX m f_u).totalTruncationEdge)
  exact hNat _ hMapId

/-- Identity law for `bandOverEdge` on underlying arrows in `h(Fun(Δ¹, X))`. -/
private theorem arrowMap_bandOverEdge_id {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (f_u : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    ArrowsOver.arrowMap ((Edge.id f_u).map (unbandedGerbesTarget X (m + 2)))
        (bandOverEdge hX m (Edge.id f_u)) = 𝟙 _ := by
  rw [bandOverEdge_id]
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f_u
  have hMapId : (Edge.id f_u).map (unbandedGerbesTarget X (m + 2)) = Edge.id S := Edge.map_id _ _
  have hAux : ∀ (e' : Edge S S) (he' : e' = Edge.id S),
      ArrowsOver.arrowMap e'
        (he'.symm ▸ homMk (idArrowOverId S (gerbeBandDescentData hX m f_u).band.sliceVertex)) = 𝟙 _ := by
    intro e' he'; subst he'
    exact ArrowsOver.arrowMap_idArrowOverId S (gerbeBandDescentData hX m f_u).band.sliceVertex
  exact hAux _ hMapId

/-- Composition law for `bandOverEdge` in `h(ArrowsOverTriangle αBase)`. -/
private theorem bandOverEdge_comp {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f₀ f₁ f₂ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    {s₁ : Edge f₀ f₁} {s₂ : Edge f₁ f₂} {s₁₂ : Edge f₀ f₂}
    (α : Edge.CompStruct s₁ s₂ s₁₂) :
    let αBase := α.map (unbandedGerbesTarget X (m + 2))
    ArrowsOverTriangle.map₀₁ αBase (bandOverEdge hX m s₁) ≫
        ArrowsOverTriangle.map₁₂ αBase (bandOverEdge hX m s₂) =
      ArrowsOverTriangle.map₀₂ αBase (bandOverEdge hX m s₁₂) := by
  intro αBase
  apply ArrowsOverTriangle.eq_of_comp_ofVertex₀ αBase hX.connectivityAmbient.isCartesianFibration
    (gerbeBandDescentData hX m f₀).isLocalizationMorphism_totalTruncationEdge
    (gerbeBandDescentData hX m f₂).band.isTruncatedObject_sliceVertex
  rw [← Category.assoc, ← ArrowsOverTriangle.map₀₁_comp_ofSource, bandOverEdge_spec,
    ArrowsOverTriangle.map₀₁_comp_ofTarget, Category.assoc,
    ← ArrowsOverTriangle.map₁₂_comp_ofSource, bandOverEdge_spec,
    ArrowsOverTriangle.map₁₂_comp_ofTarget, ← Category.assoc, cotensorOverEdge_comp,
    ← ArrowsOverTriangle.map₀₂_comp_ofTarget, ← bandOverEdge_spec,
    ArrowsOverTriangle.map₀₂_comp_ofSource]

end

end HigherToposTheory.RelativeBandFunctor
