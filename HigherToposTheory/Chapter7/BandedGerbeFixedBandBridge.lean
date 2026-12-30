module

public import HigherToposTheory.Chapter7.BandedGerbeIdentityEquivalence
public import HigherToposTheory.Chapter7.BandedGerbeLemma72225
public import HigherToposTheory.Chapter7.RelativeBandFunctor
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.ConstantConeShapes
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SliceProducts
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
-- The private nerve unit formulas compute its values on vertices and edges.
import all HigherToposTheory.Chapter2.NCategories
-- Unfold the ambient diagram of a point slice when identifying its circle diagram.
import all HigherToposTheory.Chapter6.LimitsInSlices
-- These private facets reduce the projection through `SlicePullback.overMap`
-- and the component predicate `compositionSummandOfHomPred`.
import all HigherToposTheory.Chapter7.ArrowsOverEdge
-- The private formulas identify the chosen edge representative and compute the
-- arrow represented by the vertex of a function space.
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter2.NerveTriangleLifts
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import all HigherToposTheory.Chapter7.BandedGerbeArrowInvariance
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
-- Use the private cone and marking formulas on the original coherent gerbe edge.
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ApexCoefficientMap
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandInverseImageProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CastBandIdentity
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowCones
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowEdges
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.RelativeBandFunctor.MarkedAmbientComponents
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Markings
import all HigherToposTheory.Chapter7.RelativeBandFunctor.PointedSliceFibreProducts
import all HigherToposTheory.Chapter7.RelativeBandFunctor.PostcompGerbeRepresentative
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ProjectedRightCone
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceFaceBoundaryComparisons
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceIsoConeFace
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SlicePullbackConeFace
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import HigherToposTheory.Foundations.NaturalMonoidStructures
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Marked-vertex agreement for HTT Lemma 7.2.2.25

For a pointed trivial gerbe and a marked target gerbe, compare the fixed-band
mapping space with the identity-band summand of the ambient arrow mapping space.

Every arrow homotopy class factors through a Cartesian square. On such a
factorization, both band predicates force the slice morphism to be invertible.
The remaining classifier premise says that the unique unbanded component
preserves the two markings precisely when the slice morphism induces the identity
on the band. The geometric slice pullback and its comparison data are constructed
here. The marked mapping-space equivalence follows from the component agreement
and the explicit identity-band summand equivalence.

The construction applies in each positive degree, including degree one with an
abelian coefficient band. See HTT Lemma 7.2.2.25, printed pages 733–734, and the
mapping-space distinction explained in Hub #3662.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeIdentityEquivalence
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.ToposCohomologyGroups
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint componentSubcomplex
    exists_edge_of_homotopyCategory_hom leftMappingSpace leftMappingSpaceMap
    simplicialJoinAssociator simplicialJoinInl_comp_associator simplicialJoinNondegenerateEmbedding)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.BandedGerbeFixedBandBridge

noncomputable section

/-! ## Section 1: Unconditional arrow-category factorization and component transport -/

section ArrowFactorization

variable {C : SSet.{u}} {S Y : C _⦋0⦌}

/-- Canonical base vertex `b : Δ[0] ⟶ baseMappingAmbient S Y` associated to any edge
`h : Edge S Y`, constructed via the degenerate `2`-simplex `σ₀(h) : Δ[2] ⟶ Δ[1] ⟶ C`. -/
@[expose] def baseVertexOfEdge (h : Edge S Y) :
    (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y :=
  let β : simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u}) ⟶ C :=
    arrowTriangleIso.{u}.hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫
      SSet.yonedaEquiv.symm h.edge
  have hβ_inl : simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) ≫ β = SSet.const S := by
    have hcomp : simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) ≫
        arrowTriangleIso.{u}.hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      dsimp only [arrowTriangleIso]
      rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
        ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl (Δ[1] : SSet.{u}) _),
        simplicialJoinStdIso_inl, ← stdSimplex.map_comp]
      have hfac : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (0 : Fin 2) =
          SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2) := by
        apply SimplexCategory.Hom.ext
        ext i
        fin_cases i <;> rfl
      rw [hfac]
      have hconst : stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)) =
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
      rw [hconst, SSet.comp_const]
    dsimp only [β]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInl _ _), hcomp]
    have hδ1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : ArrowShape.{u} ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from ArrowShape.{u} ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hδ1, Category.assoc, h.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hβ_inr : simplicialJoinInr ArrowShape.{u} (Δ[0] : SSet.{u}) ≫ β = SSet.const Y := by
    have hcomp : simplicialJoinInr ArrowShape.{u} (Δ[0] : SSet.{u}) ≫
        arrowTriangleIso.{u}.hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        stdSimplex.δ (0 : Fin 2) := by
      dsimp only [arrowTriangleIso]
      rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
        ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        Category.assoc, ← Category.assoc (simplicialJoinInr (Δ[1] : SSet.{u}) _),
        simplicialJoinStdIso_inr, ← stdSimplex.map_comp]
      congr 1
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl
    dsimp only [β]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInr _ _), hcomp,
      h.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  pullback.lift
    ((simplicialUndercategoryHomEquiv (SSet.const S : ArrowShape.{u} ⟶ C) Δ[0]).symm ⟨β, hβ_inl⟩)
    (𝟙 (Δ[0] : SSet.{u}))
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, hβ_inr,
        Category.id_comp])

/-- The `1 → 2` target edge of `baseVertexOfEdge h` recovers `h` strictly. -/
theorem fiberTargetEdgeOfVertex_baseVertexOfEdge (h : Edge S Y) :
    fiberTargetEdgeOfVertex (baseVertexOfEdge h) = h := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_fiberTargetEdgeOfVertex]
  have hβ : baseTriangleOfVertex (baseVertexOfEdge h) =
      arrowTriangleIso.{u}.hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫
        SSet.yonedaEquiv.symm h.edge := by
    dsimp only [baseTriangleOfVertex, baseVertexOfEdge]
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  rw [hβ]
  have h12 : arrowShapeIso.{u}.inv ≫
      simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      arrowTriangleIso.{u}.hom = stdSimplex.δ (0 : Fin 3) := by
    dsimp only [arrowTriangleIso]
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
      ← Category.assoc _ (simplicialJoinBifunctor.map _),
      Category.assoc arrowShapeIso.inv,
      ← Category.assoc (simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 (Δ[0] : SSet.{u}))),
      ← Functor.map_comp, prod_comp, targetPoint_arrowShapeIso, Category.id_comp,
      show (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ×ₘ 𝟙 (Δ[0] : SSet.{u}) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ stdSimplex.map (𝟙 ⦋0⦌) by
          exact congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ Δ[0] ↦ stdSimplex.δ (0 : Fin 2) ×ₘ k)
            (CategoryTheory.Functor.map_id stdSimplex ⦋0⦌).symm]
    have hnat := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [hnat, ← Category.assoc]
    have hinv : arrowShapeIso.{u}.inv ≫ (simplicialJoinStdIso 0 0).hom =
        𝟙 (Δ[1] : SSet.{u}) := by
      dsimp only [arrowShapeIso]
      exact Iso.inv_hom_id _
    rw [hinv, Category.id_comp]
    congr 1
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i <;> rfl
  have hδσ : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u}) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 _
    have hs : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ :=
      SimplexCategory.δ_comp_σ_self' (by decide)
    rw [← stdSimplex.map_comp, hs]
    exact CategoryTheory.Functor.map_id stdSimplex _
  rw [← Category.assoc, ← Category.assoc, Category.assoc arrowShapeIso.inv, h12,
    ← Category.assoc, hδσ, Category.id_comp]

private theorem homMk_arrowsOver_toArrow_eq_aux [C.Quasicategory]
    (K_S : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk K_S ⟶ HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
    (c : Edge ((ArrowsOver.ofSource (fiberTargetEdgeOfVertex b)).app (op ⦋0⦌) K_S)
      ((ArrowsOver.ofTarget (fiberTargetEdgeOfVertex b)).app (op ⦋0⦌) g_slice))
    (hc : homMk c =
      homotopyCategoryMap (ArrowsOver.ofSource (fiberTargetEdgeOfVertex b)) φ ≫
        homMk (Ph.overEdge g_slice)) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk ((c.map (ArrowsOver.toArrow (fiberTargetEdgeOfVertex b))).ofEq
      (ConcreteCategory.congr_hom
        (congr_app (ArrowsOver.ofSource_toArrow (fiberTargetEdgeOfVertex b)) (op ⦋0⦌)) K_S)
      (ConcreteCategory.congr_hom
        (congr_app (ArrowsOver.ofTarget_toArrow (fiberTargetEdgeOfVertex b)) (op ⦋0⦌)) g_slice)) =
      (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ ≫
        homMk (cartesianSquareEdge g_slice b Ph) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let h := fiberTargetEdgeOfVertex b
  have hmap := congrArg (homotopyCategoryMap (ArrowsOver.toArrow h)) hc
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_homMk] at hmap
  obtain ⟨eφ₀, heφ₀⟩ := exists_edge_of_homotopyCategory_hom φ
  let eφ : Edge K_S (Ph.functor.app (op ⦋0⦌) g_slice) := eφ₀.ofEq rfl rfl
  have heφ : homMk eφ = φ := heφ₀
  subst heφ
  have hφ_src : homotopyCategoryMap (ArrowsOver.ofSource h) (homMk eφ) =
      homMk (eφ.map (ArrowsOver.ofSource h)) := rfl
  rw [hφ_src, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk] at hmap
  have h1 : ((eφ.map (ArrowsOver.ofSource h)).map (ArrowsOver.toArrow h)).edge =
      (eφ.map (overcategoryArrow (SSet.const S))).edge := by
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
    exact ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h) (op ⦋1⦌)) eφ.edge
  have h2 : ((Ph.overEdge g_slice).map (ArrowsOver.toArrow h)).edge =
      (cartesianSquareEdge g_slice b Ph).edge := by
    rw [Edge.map_edge]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Ph.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, ArrowsOver.toArrow, pullback.lift_fst]
    exact (Equiv.symm_apply_apply _ _).symm
  have hKey {u₁ u₂ v₁ v₂ w₁ w₂ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
      (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
      {p₁ : Edge u₁ w₁} {q₁ : Edge u₁ v₁} {q₂ : Edge u₂ v₂}
      {r₁ : Edge v₁ w₁} {r₂ : Edge v₂ w₂}
      (hq : q₁.edge = q₂.edge) (hr : r₁.edge = r₂.edge)
      (heq : homMk p₁ = homMk q₁ ≫ homMk r₁) :
      homMk (p₁.ofEq hu hw) = homMk q₂ ≫ homMk r₂ := by
    subst hu hv hw
    rw [show p₁.ofEq rfl rfl = p₁ from Edge.ext rfl, ← Edge.ext hq, ← Edge.ext hr]
    exact heq
  exact hKey _ (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h) (op ⦋0⦌)) _)
    _ h1 h2 hmap

/-- **Unconditional arrow-category factorization through `postcompCartSquare`:**
For any quasicategory `C`, section `α : ArrowShape ⟶ C_{/S}`, relative object `g_slice : C_{/Y}`,
and any homotopy class `F : target(sectionArrow α) ⟶ overcategoryArrow Y g_slice` in
`h(Fun(Δ¹, C))`, there exists a base vertex `b : Δ[0] ⟶ baseMappingAmbient S Y` such that for
EVERY slice pullback `Ph` along `fiberTargetEdgeOfVertex b`, there exists a slice morphism
`φ : target(α) ⟶ Ph.functor g_slice` in `h(C_{/S})` satisfying
`postcompCartSquare α g_slice b Ph φ = F`. -/
theorem exists_postcompCartSquare_of_arrowHom [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (F : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)) :
    ∃ b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y,
      ∀ (Ph : SlicePullback (SSet.const S) (SSet.const Y)
          (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)),
        ∃ φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
            HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice),
          postcompCartSquare α g_slice b Ph φ = F := by
  let K_S := SSet.yonedaEquiv (targetPoint ≫ α)
  have hf_eq : SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) =
      (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S := by
    rw [sectionArrow, ← Category.assoc, SSet.yonedaEquiv_comp]
  let F' : HomotopyCategory.mk ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice) :=
    eqToHom (congrArg HomotopyCategory.mk hf_eq.symm) ≫ F
  obtain ⟨s₀, hs₀⟩ := exists_edge_of_homotopyCategory_hom F'
  let s : Edge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K_S)
      ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice) := s₀.ofEq rfl rfl
  have hs : homMk s = F' := hs₀
  let h : Edge S Y :=
    (s.map (arrowEndpoint C 1)).ofEq
      (overcategoryArrow_app_arrowEndpoint_one S K_S)
      (overcategoryArrow_app_arrowEndpoint_one Y g_slice)
  let b := baseVertexOfEdge h
  have hb : fiberTargetEdgeOfVertex b = h := fiberTargetEdgeOfVertex_baseVertexOfEdge h
  refine ⟨b, fun Ph ↦ ?_⟩
  let h' := fiberTargetEdgeOfVertex b
  have hsArr : SSet.yonedaEquiv.symm s.edge ≫ arrowEndpoint C 1 =
      𝟙 (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm h'.edge := by
    rw [Category.id_comp]
    dsimp only [h']
    rw [hb]
    exact SSet.yonedaEquiv_symm_comp s.edge (arrowEndpoint C 1)
  let m : (Δ[1] : SSet.{u}) ⟶ ArrowsOver h' :=
    pullback.lift (SSet.yonedaEquiv.symm s.edge) (𝟙 Δ[1]) hsArr
  let c : Edge ((ArrowsOver.ofSource h').app (op ⦋0⦌) K_S)
      ((ArrowsOver.ofTarget h').app (op ⦋0⦌) g_slice) :=
    Edge.mk (SSet.yonedaEquiv m)
      (by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
            pullback.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm, s.src_eq,
            SSet.yonedaEquiv_symm_comp]
          have hsrc := ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOver.ofSource_toArrow h') (op ⦋0⦌)) K_S
          exact congrArg SSet.yonedaEquiv.symm hsrc.symm
        · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
            pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
          have hsrc : (ArrowsOver.toInterval h').app (op ⦋0⦌)
              ((ArrowsOver.ofSource h').app (op ⦋0⦌) K_S) = stdSimplex.obj₀Equiv.symm 0 := by
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (ArrowsOver.ofSource_toInterval h') (op ⦋0⦌)) K_S
            exact h1.trans (BandedGerbeMappingEquivalence.const_app_zero _ _)
          change stdSimplex.δ (1 : Fin 2) = SSet.yonedaEquiv.symm _
          rw [hsrc, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_one_eq_const])
      (by
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
            pullback.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm, s.tgt_eq,
            SSet.yonedaEquiv_symm_comp]
          have htgt := ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow h') (op ⦋0⦌)) g_slice
          exact congrArg SSet.yonedaEquiv.symm htgt.symm
        · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
            pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
          have htgt : (ArrowsOver.toInterval h').app (op ⦋0⦌)
              ((ArrowsOver.ofTarget h').app (op ⦋0⦌) g_slice) = stdSimplex.obj₀Equiv.symm 1 := by
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (ArrowsOver.ofTarget_toInterval h') (op ⦋0⦌)) g_slice
            exact h1.trans (BandedGerbeMappingEquivalence.const_app_zero _ _)
          change stdSimplex.δ (0 : Fin 2) = SSet.yonedaEquiv.symm _
          rw [htgt, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const])
  let φ := Ph.factorOverEdge (homMk c)
  have hfac := Ph.factorOverEdge_spec (homMk c)
  have hArr := homMk_arrowsOver_toArrow_eq_aux K_S g_slice b Ph φ c hfac.symm
  have hc_edge : ((c.map (ArrowsOver.toArrow h')).ofEq
      (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofSource_toArrow h') (op ⦋0⦌)) K_S)
      (ConcreteCategory.congr_hom (congr_app (ArrowsOver.ofTarget_toArrow h') (op ⦋0⦌)) g_slice)) = s := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (c.map (ArrowsOver.toArrow h')).edge = SSet.yonedaEquiv.symm s.edge
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv m) ≫ ArrowsOver.toArrow h' =
      SSet.yonedaEquiv.symm s.edge
    rw [Equiv.symm_apply_apply]
    exact pullback.lift_fst _ _ _
  rw [hc_edge, hs] at hArr
  refine ⟨φ, ?_⟩
  have hfactor := congrArg (fun k ↦ eqToHom (congrArg HomotopyCategory.mk hf_eq) ≫ k) hArr.symm
  exact hfactor.trans (by
    dsimp only [F']
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])

/-- Endpoint transport law for `leftMappingSpaceComponentsEquiv` along `eqToHom`. -/
theorem leftMappingSpaceComponentsEquiv_mapπ₀_eqToHom [C.Quasicategory]
    {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (c : π₀ (leftMappingSpace x₁ y₁)) :
    leftMappingSpaceComponentsEquiv x₂ y₂
        (mapπ₀ (eqToHom (congrArg₂ leftMappingSpace hx hy)) c) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
        leftMappingSpaceComponentsEquiv x₁ y₁ c ≫
        eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  simp only [eqToHom_refl, mapπ₀_id_apply, Category.id_comp, Category.comp_id]

/-- Evaluating `leftMappingSpaceComponentsEquiv` after `arrowMappingAmbientToLeftMapping α g`
recovers the exact homotopy class tested by `compositionSummandOfHomPred (sectionArrow α) g`. -/
theorem leftMappingSpaceComponentsEquiv_arrowMappingAmbientToLeftMapping [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (c : π₀ (arrowMappingAmbient α g)) :
    leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g
        (mapπ₀ (arrowMappingAmbientToLeftMapping α g) c) =
      leftMappingSpaceComponentsEquiv
          (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
          (SSet.yonedaEquiv (SSet.const g))
          (mapπ₀ (UndercategoryMappingFiber.terminalComparison (sectionArrow α) (SSet.const g)) c) ≫
        eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const g)) := by
  unfold arrowMappingAmbientToLeftMapping
  rw [mapπ₀_comp_apply]
  have h := leftMappingSpaceComponentsEquiv_mapπ₀_eqToHom
    (C := (ihom (Δ[1] : SSet.{u})).obj C)
    (rfl : SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) = _)
    (SSet.yonedaEquiv_const g)
    (mapπ₀ (UndercategoryMappingFiber.terminalComparison (sectionArrow α) (SSet.const g)) c)
  simpa only [eqToIso.hom, eqToHom_refl, Category.id_comp] using h

/-- Direct expression of `compositionSummandOfHomPred (sectionArrow α) g Q_arr` via
`arrowMappingAmbientToLeftMapping α g`. -/
theorem compositionSummandOfHomPred_iff_arrowMappingAmbientToLeftMapping [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (Q_arr : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk g) → Prop)
    (c : π₀ (arrowMappingAmbient α g)) :
    compositionSummandOfHomPred (sectionArrow α) g Q_arr c ↔
      Q_arr (leftMappingSpaceComponentsEquiv _ g
        (mapπ₀ (arrowMappingAmbientToLeftMapping α g) c)) := by
  rw [leftMappingSpaceComponentsEquiv_arrowMappingAmbientToLeftMapping]
  rfl

end ArrowFactorization

/-! ## Section 2: Marked-vertex agreement `hP` (uniform for `n = m + 1 ≥ 1`) -/

section MarkedVertexAgreement

variable {X : SSet.{u + 1}} [X.Quasicategory]

private theorem exists_productCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (x y : X _⦋0⦌) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
      (_ : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const x) (SSet.const y))
      (_ : IsLimitDiagram q)
      (π₁ : Edge (limitConeApex q) x) (π₂ : Edge (limitConeApex q) y),
      SSet.yonedaEquiv.symm π₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q ∧
      SSet.yonedaEquiv.symm π₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q := by
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram twoPoints
    (coprod.desc (SSet.const x) (SSet.const y))
  have leg (j : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) (z : X _⦋0⦌)
      (hj : j ≫ coprod.desc (SSet.const x) (SSet.const y) = SSet.const z) :
      ∃ p : Edge (limitConeApex q) z,
        SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ j) ≫ q := by
    have hconst : SSet.const (SSet.yonedaEquiv j) = j :=
      (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    have hz : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (SSet.yonedaEquiv j) = z := by
      rw [← SSet.yonedaEquiv_comp, hq, hj, SSet.yonedaEquiv_const]
    refine ⟨(limitConeLeg q (SSet.yonedaEquiv j)).ofEq rfl hz, ?_⟩
    change SSet.yonedaEquiv.symm (limitConeLeg q (SSet.yonedaEquiv j)).edge = _
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, hconst]
  obtain ⟨p₁, hp₁⟩ := leg coprod.inl x (coprod.inl_desc _ _)
  obtain ⟨p₂, hp₂⟩ := leg coprod.inr y (coprod.inr_desc _ _)
  exact ⟨q, hq, hlim, p₁, p₂, hp₁, hp₂⟩

/-- Choices for pulling the target gerbe and its band back to the source slice. -/
structure SliceBandPullbackData {S Y : X _⦋0⦌} (g_slice : (sliceAt X Y) _⦋0⦌)
    (a : (sliceAt X S) _⦋0⦌) (e : Edge S Y) where
  pullback : SlicePullback (SSet.const S) (SSet.const Y)
    (SSet.yonedaEquiv.symm e.edge)
  geometricMorphism : GeometricMorphism.{u, u + 1} (sliceAt X S) (sliceAt X Y)
  inverseImage_eq : geometricMorphism.inverseImage = pullback.functor
  cone : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S
  cone_base : simplicialJoinInr _ _ ≫ cone =
    coprod.desc (SSet.const (pullback.functor.app (op ⦋0⦌) g_slice)) (SSet.const a)
  cone_limit : IsLimitDiagram cone
  firstLeg : Edge (limitConeApex cone) (pullback.functor.app (op ⦋0⦌) g_slice)
  secondLeg : Edge (limitConeApex cone) a
  firstLeg_eq : SSet.yonedaEquiv.symm firstLeg.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ cone
  secondLeg_eq : SSet.yonedaEquiv.symm secondLeg.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ cone

/-- Choose a geometric slice pullback and the product cone used to express the pulled-back band. -/
noncomputable def sliceBandPullbackData (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    (g_slice : (sliceAt X Y) _⦋0⦌) (a : (sliceAt X S) _⦋0⦌)
    (e : Edge S Y) :
    SliceBandPullbackData g_slice a e := by
  apply Classical.choice
  obtain ⟨P, f, hf⟩ := hX.exists_slicePullback_geometricMorphism e
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim, p₁, p₂, hp₁, hp₂⟩ :=
    exists_productCone f.sourceTopos (P.functor.app (op ⦋0⦌) g_slice) a
  exact ⟨⟨P, f, hf, q, hq, hlim, p₁, p₂, hp₁, hp₂⟩⟩

/-- The homotopy category in which the pulled-back band is compared. -/
@[instance_reducible]
noncomputable def SliceBandPullbackData.cartesianMonoidal {S Y : X _⦋0⦌}
    {g_slice : (sliceAt X Y) _⦋0⦌} {a : (sliceAt X S) _⦋0⦌}
    {e : Edge S Y}
    (d : SliceBandPullbackData g_slice a e) :
    CartesianMonoidalCategory
      (sliceAt (sliceAt X S) (d.pullback.functor.app (op ⦋0⦌) g_slice)).HomotopyCategory := by
  let : HasFiniteProducts
      (sliceAt (sliceAt X S) (d.pullback.functor.app (op ⦋0⦌) g_slice)).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
      (isInfinityTopos_simplicialOvercategory d.geometricMorphism.sourceTopos _)
  exact CartesianMonoidalCategory.ofHasFiniteProducts

/-- Forgetting a band marking sends a fixed-band component to a pullback-square
component in the arrow category. -/
theorem isPullbackSquareComponent_of_isBandedPullbackSquareComponent
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (F : B_A ⥤ B)
    (f_A g_A : (bandedGerbesPullback n χ F) _⦋0⦌)
    {c : π₀ (leftMappingSpace ((bandedGerbesIncl n χ F).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ F).app (op ⦋0⦌) g_A))}
    (hc : isBandedPullbackSquareComponent n χ F f_A g_A c) :
    isPullbackSquareComponent ((bandedGerbesIncl n χ F).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ F).app (op ⦋0⦌) g_A) c := by
  let f_u := (pullback.fst χ (nerveMap F)).app (op ⦋0⦌) f_A
  let g_u := (pullback.fst χ (nerveMap F)).app (op ⦋0⦌) g_A
  obtain ⟨c_u, hc_u, _⟩ := hc
  rw [← hc_u]
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c_u
  let e := leftMappingSpaceUnbandedGerbesIso hX n f_u g_u
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f_u g_u) (op ⦋0⦌)) v
  change (e.hom.app (op ⦋0⦌) v).val =
    (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).app (op ⦋0⦌) v at h
  rw [mapπ₀_mk, ← h]
  exact (LeanFormalizations.Quasicategories.mem_componentSubcomplex_obj_zero
    (isPullbackSquareComponent ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u)) _).1
    (e.hom.app (op ⦋0⦌) v).property


/-- **Unconditional Level 3 → Level 2 slice-isomorphism extraction:**
Any component in `isBandedPullbackSquareComponent` lying over `postcompCartSquare α g_slice b Ph φ`
is automatically a pullback square, so `IsIso φ` holds unconditionally in `h(X_{/S})`. -/
theorem isIso_of_isBandedPullbackSquareComponent_postcompCartSquare
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) {S Y : X _⦋0⦌}
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ_band : B_A ⥤ B)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (f_A g_A : (bandedGerbesPullback n χ φ_band) _⦋0⦌)
    (hf_A : (bandedGerbesIncl n χ φ_band).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl n χ φ_band).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
    (hBanded : isBandedPullbackSquareComponent n χ φ_band f_A g_A
      ((leftMappingSpaceComponentsEquiv _ _).symm
        (eqToHom (congrArg HomotopyCategory.mk hf_A) ≫
          postcompCartSquare α g_slice b Ph φ ≫
          eqToHom (congrArg HomotopyCategory.mk hg_A.symm)))) :
    IsIso φ := by
  have hpb :=
    isPullbackSquareComponent_of_isBandedPullbackSquareComponent hX n χ φ_band f_A g_A hBanded
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  unfold isPullbackSquareComponent at hpb
  rw [Equiv.apply_symm_apply, cartesianMorphisms_isIso_comp_iff,
    cartesianMorphisms_comp_iff (cartesianMorphisms_of_isIso _)] at hpb
  exact (cartesianMorphisms_postcompCartSquare_iff_isIso α g_slice b Ph φ).1 hpb

/-- **Unconditional identity-band → slice-isomorphism extraction (`n = m + 1 ≥ 1`):**
If `postcompCartSquare α g_slice b Ph φ` satisfies `#2301`'s `arrowIdentityBandPred`, then `IsIso φ`
holds unconditionally in `h(X_{/S})`, combining `#2301`'s `arrowIdentityBandPred_postcompCartSquare_iff`
and `#2293`'s `isIso_of_inducedSliceEndOfBanding_eq_id`. -/
theorem isIso_of_arrowIdentityBandPred_postcompCartSquare
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandK :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ_gm : GeometricMorphism.{u, u + 1} (sliceAt X S) (sliceAt X Y))
    (hφ : φ_gm.inverseImage = Ph.functor)
    {qgS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqgS : simplicialJoinInr _ _ ≫ qgS =
      coprod.desc (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimgS : IsLimitDiagram qgS)
    {πgS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      (Ph.functor.app (op ⦋0⦌) g_slice)}
    {πgS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      A_S.val}
    (hgS₁ : SSet.yonedaEquiv.symm πgS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgS)
    (hgS₂ : SSet.yonedaEquiv.symm πgS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgS)
    [cartSliceGS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).HomotopyCategory]
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
    (hPred :
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
        α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
        (postcompCartSquare α g_slice b Ph φ)) :
    IsIso φ := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  have hEnd :
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      inducedSliceEndOfBanding φ_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
        hqgS hlimgS hgS₁ hgS₂ bandK
        (gerbeBanding_slicePullback hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
          A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
          hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)) φ = 𝟙 _ :=
    (arrowIdentityBandPred_postcompCartSquare_iff hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
      b Ph φ_gm hφ hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ).2 hPred
  have hgrp :
      grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS) =
      (hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂) :=
    grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS
  let bandK1 := gerbeBandingCastGrp πS.sourceTopos hgrp.symm bandK
  let bandgS1 := gerbeBandingCastGrp πS.sourceTopos hgrp.symm
    (gerbeBanding_slicePullback hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
      hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS))
  have ht_α : IsFinal (sliceAt X S)
      (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
    rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
  have hgS : IsGerbe (m + 1) (Ph.functor.app (op ⦋0⦌) g_slice) :=
    hφ ▸ isGerbe_inverseImage φ_gm hg
  have hEnd1 :
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      inducedSliceEndOfBanding πS.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
        hqgS hlimgS hgS₁ hgS₂ bandK1 bandgS1 φ = 𝟙 _ := by
    have hcast : ∀ {g₁ g₂ : GrpObj (HomotopyCategory.mk A_S.val)} (hg_eq : g₁ = g₂)
        (b₁ : @GerbeBanding _ _ πS.sourceTopos _ m _ A_S g₂ _ hqKS hlimKS _ _ hKS₁ hKS₂)
        (b₂ : @GerbeBanding _ _ πS.sourceTopos _ m _ A_S g₂ _ hqgS hlimgS _ _ hgS₁ hgS₂),
        @inducedSliceEndOfBanding _ _ πS.sourceTopos _ m _ _ A_S g₁ _ hqKS hlimKS _ _ hKS₁ hKS₂
          _ hqgS hlimgS _ _ hgS₁ hgS₂
          (gerbeBandingCastGrp πS.sourceTopos hg_eq.symm b₁)
          (gerbeBandingCastGrp πS.sourceTopos hg_eq.symm b₂) φ =
        @inducedSliceEndOfBanding _ _ πS.sourceTopos _ m _ _ A_S g₂ _ hqKS hlimKS _ _ hKS₁ hKS₂
          _ hqgS hlimgS _ _ hgS₁ hgS₂ b₁ b₂ φ := by
      rintro _ _ rfl _ _; rfl
    rw [hcast hgrp]
    exact hEnd
  exact isIso_of_inducedSliceEndOfBanding_eq_id πS.sourceTopos m α
    (Ph.functor.app (op ⦋0⦌) g_slice) ht_α hu_α hgS A_S (commGrpInverseImage πS A_comm)
    (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
    hqKS hlimKS hKS₁ hKS₂ hqgS hlimgS hgS₁ hgS₂ bandK1 bandgS1 φ hEnd1

/-- **Fiberwise marked-vertex agreement on `postcompCartSquare` (all slice morphisms `φ`, without
assuming `IsIso φ`):**
Given a slice pullback `(Ph, φ_gm, hφ, qgS, ...)` over `b` satisfying the minimal classifier
compatibility `hχ_fib` on slice isomorphisms, `isBandedPullbackSquareComponent` agrees with
`arrowIdentityBandPred` on `postcompCartSquare α g_slice b Ph φ` for **every** slice morphism `φ`. -/
theorem isBandedPullbackSquareComponent_postcompCartSquare_iff_arrowIdentityBandPred
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandK :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    {B : Type (u + 1)} [Category.{u + 1} B] (c₀ : B)
    (χ : (unbandedGerbes X (m + 1) : SSet.{u + 1}) ⟶ nerve B)
    (f_A g_A : (bandedGerbesPullback (m + 1) χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ_gm : GeometricMorphism.{u, u + 1} (sliceAt X S) (sliceAt X Y))
    (hφ : φ_gm.inverseImage = Ph.functor)
    {qgS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqgS : simplicialJoinInr _ _ ≫ qgS =
      coprod.desc (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimgS : IsLimitDiagram qgS)
    {πgS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      (Ph.functor.app (op ⦋0⦌) g_slice)}
    {πgS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      A_S.val}
    (hgS₁ : SSet.yonedaEquiv.symm πgS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgS)
    (hgS₂ : SSet.yonedaEquiv.symm πgS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgS)
    [cartSliceGS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).HomotopyCategory]
    (hχ_fib :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
      let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
      ∀ (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
          HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice))
        (hIso : IsIso φ),
        let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
          α g_slice b Ph f_u g_u hf_A hg_A φ hIso).choose
        isFixedBandComponent (m + 1) χ (Over.forget c₀) f_A g_A c_u ↔
          inducedSliceEndOfBanding φ_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
            hqgS hlimgS hgS₁ hgS₂ bandK
            (gerbeBanding_slicePullback hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
              A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
              hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)) φ = 𝟙 _)
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice)) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A
      ((leftMappingSpaceComponentsEquiv _ _).symm
        (eqToHom (congrArg HomotopyCategory.mk hf_A) ≫
          postcompCartSquare α g_slice b Ph φ ≫
          eqToHom (congrArg HomotopyCategory.mk hg_A.symm))) ↔
      arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
        α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
        (postcompCartSquare α g_slice b Ph φ) := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  constructor
  · intro hBanded
    have hIso : IsIso φ :=
      isIso_of_isBandedPullbackSquareComponent_postcompCartSquare hX (m + 1) χ (Over.forget c₀)
        α g_slice b Ph f_A g_A hf_A hg_A φ hBanded
    have hEq := (isBandedPullbackSquareComponent_postcompCartSquare_iff_of_isIso hX (m + 1) c₀ χ
      α g_slice b Ph f_A g_A hf_A hg_A φ hIso).1 hBanded
    have hMark := isFixedBandComponent_over_iff hX (m + 1) c₀ χ f_A g_A
      ((existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
        α g_slice b Ph _ _ hf_A hg_A φ hIso).choose)
    have hEnd := (hχ_fib φ hIso).1 (hMark.2 hEq)
    exact (arrowIdentityBandPred_postcompCartSquare_iff hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
      b Ph φ_gm hφ hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ).1 hEnd
  · intro hPred
    have hIso : IsIso φ :=
      isIso_of_arrowIdentityBandPred_postcompCartSquare hX m πS adjS A A_comm U_A_iso
        hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α g_slice hg
        hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg b Ph φ_gm hφ
        hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ hPred
    have hEnd := (arrowIdentityBandPred_postcompCartSquare_iff hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
      b Ph φ_gm hφ hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ).2 hPred
    have hMark := isFixedBandComponent_over_iff hX (m + 1) c₀ χ f_A g_A
      ((existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
        α g_slice b Ph _ _ hf_A hg_A φ hIso).choose)
    have hEq := hMark.1 ((hχ_fib φ hIso).2 hEnd)
    exact (isBandedPullbackSquareComponent_postcompCartSquare_iff_of_isIso hX (m + 1) c₀ χ
      α g_slice b Ph f_A g_A hf_A hg_A φ hIso).2 hEq

/-- **Exact marked-vertex agreement `hP` (HTT Lemma 7.2.2.25, uniform for all `n = m + 1 ≥ 1`):**
For every component `c : π₀ (arrowMappingAmbient α g)`, the Level 3 fixed-band pullback-square
predicate `RelativeBandFunctor.isBandedPullbackSquareComponent` evaluated along
`q_arr = arrowMappingAmbientToLeftMapping α g ≫ eqToHom _` agrees with `#2301`'s
`compositionSummandOfHomPred (sectionArrow α) g arrowIdentityBandPred`, given only the minimal
fiberwise classifier-compatibility hypothesis `hχ_compat` on slice isomorphisms. -/
theorem isBandedPullbackSquareComponent_iff_compositionSummandOfHomPred
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandK :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    {B : Type (u + 1)} [Category.{u + 1} B] (c₀ : B)
    (χ : (unbandedGerbes X (m + 1) : SSet.{u + 1}) ⟶ nerve B)
    (f_A g_A : (bandedGerbesPullback (m + 1) χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (hχ_compat :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
      let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
      ∀ (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y),
        let d := sliceBandPullbackData hX g_slice A_S.val (fiberTargetEdgeOfVertex b)
        letI := d.cartesianMonoidal
        ∀ (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
            HomotopyCategory.mk (d.pullback.functor.app (op ⦋0⦌) g_slice))
          (hIso : IsIso φ),
          let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
            α g_slice b d.pullback f_u g_u hf_A hg_A φ hIso).choose
          isFixedBandComponent (m + 1) χ (Over.forget c₀) f_A g_A c_u ↔
            inducedSliceEndOfBanding d.geometricMorphism.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
              d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bandK
              (gerbeBanding_slicePullback hX d.pullback d.geometricMorphism d.inverseImage_eq
                hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
                A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
                d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq (cartSliceGS := d.cartesianMonoidal)) φ = 𝟙 _) :
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
    ∀ c : π₀ (arrowMappingAmbient α g),
      isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c) ↔
        compositionSummandOfHomPred (sectionArrow α) g Q_arr c := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  dsimp only
  intro c
  let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
  let F := leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g
    (mapπ₀ (arrowMappingAmbientToLeftMapping α g) c)
  obtain ⟨b, hb⟩ := exists_postcompCartSquare_of_arrowHom α g_slice F
  let d := sliceBandPullbackData hX g_slice A_S.val (fiberTargetEdgeOfVertex b)
  let Ph := d.pullback
  obtain ⟨φ, hF⟩ := hb Ph
  have hq_eq : mapπ₀ (arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom) c =
      (leftMappingSpaceComponentsEquiv _ _).symm
        (eqToHom (congrArg HomotopyCategory.mk hf_A) ≫
          postcompCartSquare α g_slice b Ph φ ≫
          eqToHom (congrArg HomotopyCategory.mk hg_A.symm)) := by
    apply (leftMappingSpaceComponentsEquiv _ _).injective
    rw [Equiv.apply_symm_apply, mapπ₀_comp_apply]
    change leftMappingSpaceComponentsEquiv _ _
      (mapπ₀ (eqToHom (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm))
        (mapπ₀ (arrowMappingAmbientToLeftMapping α g) c)) = _
    rw [leftMappingSpaceComponentsEquiv_mapπ₀_eqToHom hf_A.symm hg_A.symm, hF]
  rw [hq_eq, compositionSummandOfHomPred_iff_arrowMappingAmbientToLeftMapping]
  change _ ↔ arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
    α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg F
  rw [← hF]
  exact isBandedPullbackSquareComponent_postcompCartSquare_iff_arrowIdentityBandPred hX m πS adjS
    A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α g_slice hg
    hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg c₀ χ f_A g_A hf_A hg_A
    b Ph d.geometricMorphism d.inverseImage_eq d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq
    (cartSliceGS := d.cartesianMonoidal) (hχ_compat b) φ

end MarkedVertexAgreement

/-! ## Section 3: Genuine fixed-band mapping-space equivalence for HTT Lemma 7.2.2.25 -/

section FixedBandMappingEquivalence

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- **HTT Lemma 7.2.2.25 — Genuine fixed-band mapping-space equivalence (uniform for all
`n = m + 1 ≥ 1`, retaining `n = 1`):**
Given any `∞`-topos `X`, `n = m + 1 ≥ 1`, abelian group object `A` in `Disc(X)`, canonical slice
section `α : id_S ⟶ K_S` over `S` with basepoint-fibre group isomorphism
`iso_α : α^*(π_{m+1} K_S) ≅ A_S`, relative `(m + 1)`-gerbe `g_slice` in `X_{/Y}` banded by `A_Y`,
and any relative band classifier `χ : Gerb_{m+1}(X) ⟶ N(B)` with fixed target band `c₀ : B` and
banded vertices `f_A, g_A` of `Gerb^A_{m+1}(X)` over `targetPoint ≫ sectionArrow α` and
`overcategoryArrow Y g_slice` satisfying the minimal fiberwise classifier compatibility
`hχ_compat` on slice isomorphisms:

1. **Marked-vertex agreement `hP`:** `isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c) ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c` for all `c : π₀ (arrowMappingAmbient α g)`,
2. **Comparison to the genuine fixed-band mapping space:** `bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀) f_A g_A q_arr : Z''_banded ⟶ leftMappingSpace f_A g_A` has a simplicial homotopy inverse,
3. **Comparison to `Map_X(S, Ỹ)`:** `(LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ θ' ≫ ev₀ : Z''_banded ⟶ leftMappingSpace S Ỹ` has a simplicial homotopy inverse, and
4. **Genuine fixed-band mapping-space equivalence:** there exists an explicit simplicial homotopy
   equivalence `e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S Ỹ`. -/
theorem exists_fixedBandMappingSpaceEquiv_lemma_7_2_2_25
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos m (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S) Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    {B : Type (u + 1)} [Category.{u + 1} B] (c₀ : B)
    (χ : (unbandedGerbes X (m + 1) : SSet.{u + 1}) ⟶ nerve B)
    (f_A g_A : (bandedGerbesPullback (m + 1) χ (Over.forget c₀)) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (hχ_compat :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      let ht_α : IsFinal (sliceAt X S)
          (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
        rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
      let bandK_S := gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
      let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
      let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
      ∀ (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y),
        let d := sliceBandPullbackData hX g_slice A_S.val (fiberTargetEdgeOfVertex b)
        letI := d.cartesianMonoidal
        ∀ (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
            HomotopyCategory.mk (d.pullback.functor.app (op ⦋0⦌) g_slice))
          (hIso : IsIso φ),
          let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
            α g_slice b d.pullback f_u g_u hf_A hg_A φ hIso).choose
          isFixedBandComponent (m + 1) χ (Over.forget c₀) f_A g_A c_u ↔
            inducedSliceEndOfBanding d.geometricMorphism.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
              d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bandK_S
              (gerbeBanding_slicePullback hX d.pullback d.geometricMorphism d.inverseImage_eq
                hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
                A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
                d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq (cartSliceGS := d.cartesianMonoidal)) φ = 𝟙 _) :
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
      fun c ↦ isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c)
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀) f_A g_A q_arr) ∧
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e := by
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let ht_α : IsFinal (sliceAt X S)
      (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
    rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
  let bandK_S :
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
    gerbeBandingCastGrp πS.sourceTopos
      (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
        (commGrpInverseImage πS A_comm)
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
  let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
  let q_arr : arrowMappingAmbient α g ⟶
      leftMappingSpace
        ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
        ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A) :=
    arrowMappingAmbientToLeftMapping α g ≫
      (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
  let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
    α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
  let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
    fun c ↦ isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A (mapπ₀ q_arr c)
  have hP : ∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c :=
    isBandedPullbackSquareComponent_iff_compositionSummandOfHomPred hX m πS adjS A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α g_slice hg
      hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg c₀ χ f_A g_A hf_A hg_A hχ_compat
  have hSummand := (hasSimplicialHomotopyInverse_bandedGerbeMappingSummand hX m πS adjS
    A A_comm U_A_iso hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α
    hqKS hlimKS hKS₁ hKS₂ piK_S Pα iso_α hiso_α g_slice hg hqgY hlimgY hgY₁ hgY₂ bandg).1
  have hq_triv : trivialKanFibrations q_arr :=
    trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_arrowMappingAmbientToLeftMapping α g)
      (trivialKanFibrations.of_isIso _)
  have hc_M : HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀) f_A g_A q_arr) :=
    hasSimplicialHomotopyInverse_bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀)
      f_A g_A q_arr hq_triv
  have : (leftMappingSpace ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl (m + 1) χ (Over.forget c₀)).app (op ⦋0⦌) g_A)).KanComplex :=
    LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex _ _
  have : (LeanFormalizations.Quasicategories.componentSubcomplex
      (isBandedPullbackSquareComponent (m + 1) χ (Over.forget c₀) f_A g_A) : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  have : (leftMappingSpace f_A g_A).KanComplex :=
    isFibrant_of_fibration
      (leftMappingSpaceBandedGerbesOverArrowIso hX (m + 1) χ (Over.forget c₀) f_A g_A).hom
  have hOut := exists_simplicialHomotopyEquiv_of_bandedMappingSpaceComparison α hα₀ g Q_arr
    hSummand P_banded hP
    (bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget c₀) f_A g_A q_arr) hc_M
  exact ⟨hP, hc_M, hOut.1, hOut.2⟩

/-- **Direct specialization to `Band(X) = RelativeBand hX` and `Band_A(X) = FixedBand hX ht_X A_comm`
(HTT Notation 7.2.2.22 & Lemma 7.2.2.25, uniform for all `n = m + 1 ≥ 1`):**
Instantiates `exists_fixedBandMappingSpaceEquiv_lemma_7_2_2_25` with `B := RelativeBand hX`,
`c₀ := finalBandObject hX ht_X A_comm`, and `Over.forget c₀ = fixedBandForget hX ht_X A_comm`. -/
theorem exists_fixedBandMappingSpaceEquiv_relativeBand_lemma_7_2_2_25
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ) {t_X S Y : X _⦋0⦌}
    (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
    [CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
    [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos m (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S) Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    (g_slice : (sliceAt X Y) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    (χ : (unbandedGerbes X (m + 1) : SSet.{u + 1}) ⟶ nerve (RelativeBand hX))
    (f_A g_A : (bandedGerbesPullback (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))) _⦋0⦌)
    (hf_A : (bandedGerbesIncl (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) f_A =
      SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    (hg_A : (bandedGerbesIncl (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) g_A =
      (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
    (hχ_compat :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      let ht_α : IsFinal (sliceAt X S)
          (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
        rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
      let bandK_S := gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
      let c₀ := finalBandObject hX ht_X A_comm
      let f_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) f_A
      let g_u := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) g_A
      ∀ (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y),
        let d := sliceBandPullbackData hX g_slice A_S.val (fiberTargetEdgeOfVertex b)
        letI := d.cartesianMonoidal
        ∀ (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
            HomotopyCategory.mk (d.pullback.functor.app (op ⦋0⦌) g_slice))
          (hIso : IsIso φ),
          let c_u := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX (m + 1)
            α g_slice b d.pullback f_u g_u hf_A hg_A φ hIso).choose
          isFixedBandComponent (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm)) f_A g_A c_u ↔
            inducedSliceEndOfBanding d.geometricMorphism.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
              d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bandK_S
              (gerbeBanding_slicePullback hX d.pullback d.geometricMorphism d.inverseImage_eq
                hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
                A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
                d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq (cartSliceGS := d.cartesianMonoidal)) φ = 𝟙 _) :
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
      fun c ↦ isBandedPullbackSquareComponent (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))
        f_A g_A (mapπ₀ q_arr c)
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX (m + 1) χ (Over.forget (finalBandObject hX ht_X A_comm))
        f_A g_A q_arr) ∧
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e :=
  exists_fixedBandMappingSpaceEquiv_lemma_7_2_2_25 hX m πS adjS A A_comm U_A_iso
    hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α hqKS hlimKS hKS₁ hKS₂
    piK_S Pα iso_α hiso_α g_slice hg hqgY hlimgY hgY₁ hgY₂ bandg
    (finalBandObject hX ht_X A_comm) χ f_A g_A hf_A hg_A hχ_compat

end FixedBandMappingEquivalence

/-! ## Fixed coefficient transport along a supplied edge -/

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compute the entire endomorphism of the discrete coefficient on a supplied
slice edge and sphere cotensor, in every positive degree. -/
theorem inducedSliceEndOfBanding_coefficient_formula {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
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
    (hQ' : simplicialJoinInr _ _ ≫ Q' = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e'))
    (hlim' : IsLimitDiagram Q')
    (hlim₀' : IsLimitDiagram (Q' ≫ arrowEndpoint X 0))
    (hlim₁' : IsLimitDiagram (Q' ≫ arrowEndpoint X 1)) :
    let J_K := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const K' : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let J_x := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x' : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let θ := inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' f'
    let a := constantSliceHomEquiv hX hKconn ((mem_fullSubcategory_obj_zero _ _).1 A.property)
      hqK' hlimK' hK₁' hK₂' hqK' hlimK' hK₁' hK₂' θ
    let π_K := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫ homMk πK₂'
    let π_x := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πx₁')) ≫ homMk πx₂'
    J_K.map bK'.iso.hom ≫ π_K ≫ a =
      canonicalSphereHomotopyGroupTotalMap hX bK'.piData bx'.piData hQ' hlim₀' hlim₁' ≫
        J_x.map bx'.iso.hom ≫ π_x := by
  intro J_K J_x θ a π_K π_x
  let θ' := inducedSliceEndOfEdge hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
    bK' bx' P' hQ' hlim₀' hlim₁'
  have hθ : θ = θ' :=
    inducedSliceEndOfBanding_eq_of_edge hX hKconn A hqK' hlimK' hK₁' hK₂'
      hqx' hlimx' hx₁' hx₂' bK' bx' f' he' P' hQ' hlim' hlim₀' hlim₁'
  have ha : π_K ≫ a = J_K.map θ' ≫ π_K := by
    dsimp only [π_K, a]
    rw [Category.assoc, constantSliceHomEquiv_spec]
    rw [← Category.assoc, ← Category.assoc]
    rw [hθ]
    simp only [sliceSourceHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  have h := sliceSourceHom_inducedSliceEndOfEdge_comp hX A hqK' hlimK' hK₁' hK₂'
    hqx' hlimx' hx₁' hx₂' bK' bx' P' hQ' hlim₀' hlim₁'
  change J_K.map θ' ≫ π_K = J_K.map bK'.iso.inv ≫
    canonicalSphereHomotopyGroupTotalMap hX bK'.piData bx'.piData hQ' hlim₀' hlim₁' ≫
      J_x.map bx'.iso.hom ≫ π_x at h
  rw [ha, h, ← J_K.map_comp_assoc, Iso.hom_inv_id, J_K.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Equality of projected constant-coefficient marks over a base edge is
checked by pulling the target mark back to the source slice. -/
theorem projectedConstantMark_eq_iff {X : SSet.{u + 1}} [X.Quasicategory]
    {S Y A : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge))
    {v₀ : (sliceAt X S) _⦋0⦌} {v₁ : (sliceAt X Y) _⦋0⦌}
    (ψ : HomotopyCategory.mk v₀ ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v₁))
    {q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = coprod.desc (SSet.const S) (SSet.const A))
    (hl₀ : IsLimitDiagram q₀)
    {p₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) S}
    {r₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) A}
    (hp₀ : SSet.yonedaEquiv.symm p₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₀)
    (hr₀ : SSet.yonedaEquiv.symm r₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₀)
    (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) Y)
    (r₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) A)
    (μ₀ : HomotopyCategory.mk v₀ ⟶ HomotopyCategory.mk (overcategoryVertex p₀))
    (μ₁ : HomotopyCategory.mk v₁ ⟶ HomotopyCategory.mk (overcategoryVertex p₁)) :
    let J₀ := simplicialOvercategoryProjection (SSet.const S)
    let J₁ := simplicialOvercategoryProjection (SSet.const Y)
    let k₀ := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₀)) ≫ homMk r₀
    let k₁ := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk r₁
    homotopyCategoryMap J₀ ψ ≫ homMk (P.edge v₁) ≫ homotopyCategoryMap J₁ μ₁ ≫ k₁ =
      homotopyCategoryMap J₀ μ₀ ≫ k₀ ↔
    ψ ≫ homotopyCategoryMap P.functor μ₁ ≫
      pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀ = μ₀ := by
  intro J₀ J₁ k₀ k₁
  let θ := pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀
  have hNat : homMk (P.edge v₁) ≫ homotopyCategoryMap J₁ μ₁ =
      homotopyCategoryMap J₀ (homotopyCategoryMap P.functor μ₁) ≫
        homMk (P.edge (overcategoryVertex p₁)) := by
    let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    obtain ⟨t, rfl⟩ := exists_edge_of_homotopyCategory_hom μ₁
    exact P.homMk_edge_naturality t
  have hCoef : homotopyCategoryMap J₀ θ ≫ k₀ =
      homMk (P.edge (overcategoryVertex p₁)) ≫ k₁ :=
    sliceSourceHom_pullbackConstantSliceMap_comp P p₁ r₁ hq₀ hl₀ hp₀ hr₀
  have hComp : homotopyCategoryMap J₀ ψ ≫ homMk (P.edge v₁) ≫ homotopyCategoryMap J₁ μ₁ ≫ k₁ =
      homotopyCategoryMap J₀ (ψ ≫ homotopyCategoryMap P.functor μ₁ ≫ θ) ≫ k₀ := by
    rw [← Category.assoc (homMk (P.edge v₁)), hNat, Category.assoc, ← hCoef]
    simp only [homotopyCategoryMap_comp, Category.assoc]
  rw [hComp]
  let E := constantSliceRepresentableEquiv hq₀ hl₀ hp₀ hr₀ (HomotopyCategory.mk v₀)
  have hE : E (ψ ≫ homotopyCategoryMap P.functor μ₁ ≫ θ) = E μ₀ ↔
      ψ ≫ homotopyCategoryMap P.functor μ₁ ≫ θ = μ₀ := E.injective.eq_iff
  simpa only [E, J₀, k₀, θ, homotopyCategoryMap, constantSliceRepresentableEquiv_apply, Category.assoc] using hE

/-! ## Relative circle apex marks in degree one -/

/-- The relative circle cotensor is computed as a limit of the circle
with its constant map to the base of the gerbe. -/
abbrev relativeCircleShape : SSet.{u + 1} :=
  simplicialJoin (∂Δ[2] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})

/-- Collapse the circle to the source and the cone point to the target
of the arrow presenting a relative gerbe. -/
def relativeCircleShapeProjection : relativeCircleShape.{u} ⟶ (Δ[1] : SSet.{u + 1}) :=
  simplicialJoinBifunctor.map
      (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
    (simplicialJoinStdIso 0 0).hom

/-- The coherent family of relative circle diagrams on degree-one gerbes. -/
def relativeCircleDiagram (X : SSet.{u + 1}) [X.Quasicategory] :
    relativeCircleShape.{u} ⟶ (ihom (unbandedGerbes X 1 : SSet.{u + 1})).obj X :=
  relativeCircleShapeProjection ≫
    curry ((β_ (unbandedGerbes X 1 : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
      uncurry (unbandedGerbesIncl X 1))

set_option backward.isDefEq.respectTransparency false in
/-- A coherent choice of limits of the relative circle diagrams. -/
theorem exists_relativeCircleLimitCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ q : simplicialLeftCone relativeCircleShape.{u} ⟶
        (ihom (unbandedGerbes X 1 : SSet.{u + 1})).obj X,
      simplicialLeftConeDiagram.app relativeCircleShape.{u} ≫ q = relativeCircleDiagram X ∧
      IsLimitDiagram q ∧
      ∀ f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex f X) := by
  let : relativeCircleShape.{u}.Finite :=
    ⟨Finite.of_injective _ (simplicialJoinNondegenerateEmbedding
      (∂Δ[2] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).injective⟩
  exact exists_pointwiseLimitDiagram (relativeCircleDiagram X) fun f ↦
    hX.connectivityAmbient.exists_isLimitDiagram _ (relativeCircleDiagram X ≫ evalAtVertex f X)

/-- The limit apex of the relative circle, coherently in the gerbe. -/
def relativeCircleApexMap {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (unbandedGerbes X 1 : SSet.{u + 1}) ⟶ X :=
  (SSet.functionSpaceVertexEquiv _ _).symm
    (limitConeApex (exists_relativeCircleLimitCone hX).choose)

/-- For marking a degree-one gerbe by a map from its relative circle apex to
a fixed coefficient, the classifier lands in the nerve of the homotopy
category of the topos. -/
def relativeCircleMarkingClassifier {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (unbandedGerbes X 1 : SSet.{u + 1}) ⟶ nerve X.HomotopyCategory :=
  relativeCircleApexMap hX ≫ nerveAdjunction.unit.app X

/-- The chosen limit cone computes the value of the apex map at a gerbe. -/
theorem relativeCircleApexMap_vertex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    (relativeCircleApexMap hX).app (op ⦋0⦌) f =
      limitConeApex ((exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X) := by
  unfold relativeCircleApexMap
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

theorem relativeCircleMarkingClassifier_obj {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    (functorOfMapToNerve (relativeCircleMarkingClassifier hX)).obj (HomotopyCategory.mk f) =
      HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) := by
  rw [functorOfMapToNerve_obj_mk]
  exact nerveAdjunction_unit_vertex _

/-- The classifier sends the original coherent edge to its map of relative
circle apexes in the homotopy category. -/
theorem relativeCircleMarkingClassifier_map_edge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    eqToHom (relativeCircleMarkingClassifier_obj hX f).symm ≫
      (functorOfMapToNerve (relativeCircleMarkingClassifier hX)).map (homMk s) ≫
        eqToHom (relativeCircleMarkingClassifier_obj hX g) =
      homMk (s.map (relativeCircleApexMap hX)) := by
  have hmap := SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk
    ((SSet.truncation 2).map (relativeCircleMarkingClassifier hX)) s
  change (functorOfMapToNerve (relativeCircleMarkingClassifier hX)).map (homMk s) =
    nerve.homEquiv (s.map (relativeCircleMarkingClassifier hX)) at hmap
  rw [hmap]
  suffices h : ComposableArrows.mk₁ (nerve.homEquiv (s.map (relativeCircleMarkingClassifier hX))) =
      ComposableArrows.mk₁ (homMk (s.map (relativeCircleApexMap hX))) by
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (congrArg ComposableArrows.arrowEquiv h)
    change nerve.homEquiv (s.map (relativeCircleMarkingClassifier hX)) =
      eqToHom _ ≫ homMk (s.map (relativeCircleApexMap hX)) ≫ eqToHom _ at h
    rw [h]
    have cancelTransport {a a' b b' : X.HomotopyCategory}
        (ha : a' = a) (hb : b' = b) (k : a ⟶ b) :
        eqToHom ha.symm ≫ (eqToHom ha ≫ k ≫ eqToHom hb.symm) ≫ eqToHom hb = k := by
      subst a' b'
      simp
    exact cancelTransport (relativeCircleMarkingClassifier_obj hX f)
      (relativeCircleMarkingClassifier_obj hX g) _
  refine (nerve.mk₁_homEquiv_apply _).trans ?_
  have h : (s.map (relativeCircleMarkingClassifier hX)).edge =
      ComposableArrows.mk₁ (homMk (Edge.mk' (s.map (relativeCircleApexMap hX)).edge)) :=
    nerveAdjunction_unit_edge _
  refine (congrArg (fun x : ComposableArrows X.HomotopyCategory 1 ↦ ComposableArrows.mk₁ x.hom) h).trans ?_
  rw [ComposableArrows.mk₁_hom]
  have mk_hom {x y : X _⦋0⦌} (t : Edge x y) :
      ComposableArrows.mk₁ (homMk (Edge.mk' t.edge)) = ComposableArrows.mk₁ (homMk t) := by
    obtain ⟨_, rfl, rfl⟩ := t
    rfl
  exact mk_hom _

/-- The simplicial pullback of relative circle apex marks with target `A`.
A degree-one fixed-band vertex is represented by a mark obtained from its
group banding after relative discrete truncation. -/
abbrev relativeCircleMarks {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (A : X.HomotopyCategory) : SSet.{u + 1} :=
  bandedGerbesPullback 1 (relativeCircleMarkingClassifier hX) (Over.forget A)

/-- A marked vertex determines a morphism from its relative circle apex to
the fixed coefficient. -/
def relativeCircleMarkOfVertex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (A : X.HomotopyCategory)
    (a : (relativeCircleMarks hX A) _⦋0⦌) :
    let χ := relativeCircleMarkingClassifier hX
    let f := (pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) a
    HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ A := by
  intro χ f
  let fMark : Over A := ((pullback.snd χ (nerveMap (Over.forget A))).app (op ⦋0⦌) a).obj 0
  have h : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) = fMark.left :=
    congrArg (fun x : (nerve X.HomotopyCategory) _⦋0⦌ ↦ x.obj 0)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget A))) (op ⦋0⦌)) a)
  exact eqToHom ((relativeCircleMarkingClassifier_obj hX f).symm.trans h) ≫ fMark.hom

set_option backward.isDefEq.respectTransparency false in
/-- For the relative circle model, the actual marked component condition on
the original coherent edge is equality of the two maps from its source apex
to the fixed coefficient. -/
theorem isFixedBandComponent_relativeCircle_iff {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (A : X.HomotopyCategory)
    (a b : (relativeCircleMarks hX A) _⦋0⦌) :
    letI : InnerFibration (unbandedGerbesTarget X 1) :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        (isRightFibration_unbandedGerbesTarget hX 1)).1.innerFibration
    letI : (unbandedGerbes X 1 : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_innerFibration (unbandedGerbesTarget X 1)
    let χ := relativeCircleMarkingClassifier hX
    let f := (pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) a
    let g := (pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) b
    ∀ (s : Edge f g),
      isFixedBandComponent 1 χ (Over.forget A) a b
        ((leftMappingSpaceComponentsEquiv f g).symm (homMk s)) ↔
      homMk (s.map (relativeCircleApexMap hX)) ≫ relativeCircleMarkOfVertex hX A b =
        relativeCircleMarkOfVertex hX A a := by
  intro χ f g s
  let : InnerFibration (unbandedGerbesTarget X 1) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_unbandedGerbesTarget hX 1)).1.innerFibration
  let : (unbandedGerbes X 1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_of_innerFibration (unbandedGerbesTarget X 1)
  refine (isFixedBandComponent_over_iff hX 1 A χ a b
    ((leftMappingSpaceComponentsEquiv f g).symm (homMk s))).trans ?_
  dsimp only
  rw [Equiv.apply_symm_apply, ← relativeCircleMarkingClassifier_map_edge]
  dsimp only [relativeCircleMarkOfVertex]
  have compare {p q p' q' l r : X.HomotopyCategory}
      (hp : p = p') (hq : q = q') (hl : p = l) (hr : q = r)
      (k : p ⟶ q) (lMark : l ⟶ A) (rMark : r ⟶ A) :
      eqToHom hl.symm ≫ k ≫ eqToHom hr ≫ rMark = lMark ↔
        (eqToHom hp.symm ≫ k ≫ eqToHom hq) ≫ (eqToHom (hq.symm.trans hr) ≫ rMark) =
          eqToHom (hp.symm.trans hl) ≫ lMark := by
    subst p' q' l r
    simp
  have hMark (v : (relativeCircleMarks hX A) _⦋0⦌) :
      (functorOfMapToNerve χ).obj (HomotopyCategory.mk
        ((pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) v)) =
        (((pullback.snd χ (nerveMap (Over.forget A))).app (op ⦋0⦌) v).obj 0).left :=
    congrArg (fun x : (nerve X.HomotopyCategory) _⦋0⦌ ↦ x.obj 0)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget A))) (op ⦋0⦌)) v)
  exact compare (relativeCircleMarkingClassifier_obj hX f) (relativeCircleMarkingClassifier_obj hX g)
    (hMark a) (hMark b) _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- At a gerbe, the relative circle diagram is the ambient diagram of
the constant circle diagram in the slice over its base. -/
theorem relativeCircleDiagram_atVertex {X : SSet.{u + 1}} [X.Quasicategory]
    (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f)
    let v := overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f))
    relativeCircleDiagram X ≫ evalAtVertex f X =
      overcategoryJoinDiagram (SSet.const S)
        (SSet.const v : (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S) := by
  intro S v
  let ι := unbandedGerbesIncl X 1
  let j := (stdSimplex.isTerminalObj₀.from (∂Δ[2] : SSet.{u + 1}))
  have hconst : (SSet.const v : (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S) =
      j ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hr : overcategoryJoinDiagram (SSet.const S) (SSet.yonedaEquiv.symm v) =
      (simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm (arrowVertexEdge (ι.app (op ⦋0⦌) f)).edge := by
    change ((simplicialOvercategoryHomEquiv (SSet.const S) (Δ[0] : SSet.{u + 1}))
      (SSet.yonedaEquiv.symm v)).val = _
    rw [← simplicialOvercategoryVertexEquiv_apply_val]
    have hEdge : (overVertexEdgeStruct S v).edge = (arrowVertexEdge (ι.app (op ⦋0⦌) f)).edge :=
      overVertexEdgeStruct_overcategoryVertex _
    rw [← hEdge]
    change _ = (simplicialJoinStdIso 0 0).hom ≫
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge S v))
    rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]
  rw [hconst, overcategoryJoinDiagram_comp, hr, ← Category.assoc]
  change _ = relativeCircleShapeProjection ≫
    SSet.yonedaEquiv.symm (arrowVertexEdge (ι.app (op ⦋0⦌) f)).edge
  unfold relativeCircleDiagram
  rw [Category.assoc, comp_evalAtVertex, uncurry_curry, ← Category.assoc (lift _ _)]
  congr 1
  rw [Category.assoc, lift_braiding_hom_assoc]
  have hι : (SSet.const f : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ ι =
      SSet.yonedaEquiv.symm (ι.app (op ⦋0⦌) f) := by rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  have hLift : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const f) =
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const f : (Δ[0] : SSet.{u + 1}) ⟶ _)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [hLift, Category.assoc, ← uncurry_natural_left, hι]
  exact (Equiv.symm_apply_apply _ _).symm

/-- A degree-one gerbe has a circle limit cone in its actual slice whose
ambient cone is the coherent cone chosen for the marking classifier. -/
theorem exists_relativeCircleLimitCone_in_slice {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f)
    let v := overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f))
    ∃ q : simplicialLeftCone (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S,
      simplicialJoinInr _ _ ≫ q = SSet.const v ∧
      overcategoryAmbientCone (SSet.const S) q =
        (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X ∧
      IsLimitDiagram q := by
  intro S v
  have h₁ := (exists_relativeCircleLimitCone hX).choose_spec.1
  have hlim := (exists_relativeCircleLimitCone hX).choose_spec.2.2 f
  refine exists_limitDiagram_overcategory _ _ ?_ hlim
  change (simplicialLeftConeDiagram.app relativeCircleShape ≫
    ((exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X)) = _
  rw [← Category.assoc, h₁]
  exact relativeCircleDiagram_atVertex f

set_option backward.isDefEq.respectTransparency false in
private theorem limitConeApex_overcategoryAmbientCone {X K L : SSet.{u + 1}} (p : L ⟶ X)
    (q : simplicialLeftCone K ⟶ simplicialOvercategory p) :
    limitConeApex (overcategoryAmbientCone p q) =
      (simplicialOvercategoryProjection p).app (op ⦋0⦌) (limitConeApex q) := by
  change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ overcategoryAmbientCone p q) =
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))
  rw [← SSet.yonedaEquiv_comp, overcategoryAmbientCone_eq]
  congr 1
  have aux (U V W : SSet.{u + 1}) :
      LeanFormalizations.Quasicategories.simplicialJoinInl U
          (LeanFormalizations.Quasicategories.simplicialJoin V W) ≫ (simplicialJoinAssociator U V W).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl U V ≫
          LeanFormalizations.Quasicategories.simplicialJoinInl
            (LeanFormalizations.Quasicategories.simplicialJoin U V) W := by
    rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinInl_comp_associator,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  exact calc
    _ = (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫ simplicialJoinInl _ L) ≫
          overcategoryJoinDiagram p q :=
      congrArg (· ≫ overcategoryJoinDiagram p q) (aux (Δ[0] : SSet.{u + 1}) K L)
    _ = _ := by
      rw [Category.assoc, simplicialJoinInl_overcategoryJoinDiagram, Category.assoc]
      rfl

/-- The classifier apex projects from any slice cone with the specified
ambient cone. The hypothesis fixes the cone maps as well as the apex. -/
theorem relativeCircleApex_eq_of_ambientCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
    {S : X _⦋0⦌} {q : simplicialLeftCone (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S}
    (hq : overcategoryAmbientCone (SSet.const S) q =
      (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X) :
    (relativeCircleApexMap hX).app (op ⦋0⦌) f =
      (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) (limitConeApex q) := by
  exact (relativeCircleApexMap_vertex hX f).trans
    ((congrArg limitConeApex hq.symm).trans (limitConeApex_overcategoryAmbientCone _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise relative circle apex has the projection of a genuine
circle-cotensor limit in the slice as its vertex. -/
theorem exists_relativeCircleApex_in_slice {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f)
    let v := overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f))
    ∃ q : simplicialLeftCone (∂Δ[2] : SSet.{u + 1}) ⟶ sliceAt X S,
      simplicialJoinInr _ _ ≫ q = SSet.const v ∧ IsLimitDiagram q ∧
      (relativeCircleApexMap hX).app (op ⦋0⦌) f =
        (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) (limitConeApex q) := by
  intro S v
  obtain ⟨q, hq, hamb, hlim⟩ := exists_relativeCircleLimitCone_in_slice hX f
  exact ⟨q, hq, hlim, relativeCircleApex_eq_of_ambientCone hX f hamb⟩

/-- Restrict the coherent relative circle limit cone to a gerbe edge. -/
def relativeCircleLimitCone_onEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    simplicialLeftCone relativeCircleShape.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  (exists_relativeCircleLimitCone hX).choose ≫ (pre (SSet.yonedaEquiv.symm s.edge)).app X

private theorem relativeCircleLimitCone_onEdge_eval {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) (i : Fin 2) :
    relativeCircleLimitCone_onEdge hX s ≫ arrowEndpoint X i =
      (exists_relativeCircleLimitCone hX).choose ≫
        evalAtVertex ((SSet.yonedaEquiv.symm s.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) X := by
  have h : evalAtVertex (stdSimplex.obj₀Equiv.symm i) X = arrowEndpoint X i := by
    rw [← Category.id_comp (evalAtVertex _ X), comp_evalAtVertex, uncurry_id_eq_ev,
      LeanFormalizations.Quasicategories.arrowEndpoint]
    congr 1
  rw [← h, relativeCircleLimitCone_onEdge, Category.assoc, pre_app_comp_evalAtVertex]

/-- The endpoint diagrams are the same coherent cones chosen at the
source and target gerbes. -/
theorem relativeCircleLimitCone_onEdge_endpoints {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    relativeCircleLimitCone_onEdge hX s ≫ arrowEndpoint X 0 =
      (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X ∧
    relativeCircleLimitCone_onEdge hX s ≫ arrowEndpoint X 1 =
      (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex g X := by
  constructor
  · rw [relativeCircleLimitCone_onEdge_eval, SlicePullback.edge_app_zero]
  · rw [relativeCircleLimitCone_onEdge_eval, SlicePullback.edge_app_one]

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCircleLimitCone_onEdge_base {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    simplicialLeftConeDiagram.app relativeCircleShape.{u} ≫ relativeCircleLimitCone_onEdge hX s =
      relativeCircleDiagram X ≫ (pre (SSet.yonedaEquiv.symm s.edge)).app X := by
  rw [relativeCircleLimitCone_onEdge, ← Category.assoc, (exists_relativeCircleLimitCone hX).choose_spec.1]

set_option backward.isDefEq.respectTransparency false in
theorem relativeCircleLimitCone_onEdge_isLimit {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    IsLimitDiagram (relativeCircleLimitCone_onEdge hX s) := by
  apply isLimitDiagram_functor_of_pointwise
  intro x
  rw [relativeCircleLimitCone_onEdge, Category.assoc, pre_app_comp_evalAtVertex]
  exact (exists_relativeCircleLimitCone hX).choose_spec.2.2 _

set_option backward.isDefEq.respectTransparency false in
theorem relativeCircleLimitCone_onEdge_base_diagram {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    simplicialLeftConeDiagram.app relativeCircleShape.{u} ≫ relativeCircleLimitCone_onEdge hX s =
      relativeCircleShapeProjection ≫
        curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
          uncurry (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1)) := by
  rw [relativeCircleLimitCone_onEdge_base, relativeCircleDiagram, Category.assoc, curry_pre_app,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the coherent relative circle cone recovers the original
edge's map on apexes, as a literal edge of the topos. -/
theorem relativeCircleApexMap_edge_eq_coneApex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    (arrowVertexEdge (limitConeApex (relativeCircleLimitCone_onEdge hX s))).edge =
      (s.map (relativeCircleApexMap hX)).edge := by
  let v := limitConeApex (exists_relativeCircleLimitCone hX).choose
  let e := SSet.yonedaEquiv.symm s.edge
  have hv : limitConeApex (relativeCircleLimitCone_onEdge hX s) =
      (SSet.functionSpaceVertexEquiv _ _) (e ≫ relativeCircleApexMap hX) := by
    have hv' := SSet.functionSpaceVertexEquiv_pre e (relativeCircleApexMap hX)
    change ((pre e).app X).app (op ⦋0⦌) ((SSet.functionSpaceVertexEquiv _ _)
      ((SSet.functionSpaceVertexEquiv _ _).symm v)) = _ at hv'
    rw [Equiv.apply_symm_apply] at hv'
    exact (SSet.yonedaEquiv_comp _ _).trans hv'
  rw [hv, arrowVertexEdge_edge_eq, BandedGerbeCompatibility.arrowVertexEquiv_functionSpaceVertexEquiv,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]

end

end HigherToposTheory.BandedGerbeFixedBandBridge

/-! ## Positive-degree cotensor cones -/

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev positive_sphereRightCone (m : ℕ) : SSet.{u + 1} :=
  simplicialJoin (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})

/-- Canonical projection `∂Δ[m + 3] ⋆ Δ[0] ⟶ Δ[1]` collapsing the sphere to `0` and the cone
point to `1`. -/
private def positive_sphereRightConeProj (m : ℕ) : positive_sphereRightCone.{u} m ⟶ (Δ[1] : SSet.{u + 1}) :=
  simplicialJoinBifunctor.map
      (stdSimplex.isTerminalObj₀.from (∂Δ[m + 1 + 1] : SSet.{u + 1}) ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫
    (simplicialJoinStdIso 0 0).hom

/-- The cone point `1` of `positive_sphereRightCone m = ∂Δ[m + 3] ⋆ Δ[0]`. -/
private abbrev positive_sphereRightConeVertex (m : ℕ) : (positive_sphereRightCone.{u} m) _⦋0⦌ :=
  (simplicialJoinInr (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)

private theorem positive_const_sphereRightConeVertex (m : ℕ) :
    (SSet.const (positive_sphereRightConeVertex.{u} m) : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone m) =
      simplicialJoinInr (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact congrArg
    ((simplicialJoinInr (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))

private theorem positive_sphereRightCone_const_vertex_comp_proj (m : ℕ) :
    (SSet.const (positive_sphereRightConeVertex.{u} m) : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone m) ≫
      positive_sphereRightConeProj m = stdSimplex.δ (0 : Fin 2) := by
  rw [positive_const_sphereRightConeVertex, positive_sphereRightConeProj, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp, simplicialJoinInr_zero_zero_comp_stdIso]

private theorem positive_overcategoryJoinDiagram_const_eq {X : SSet.{u + 1}} (m : ℕ) {S : X _⦋0⦌}
    (v : (sliceAt X S) _⦋0⦌) :
    overcategoryJoinDiagram (SSet.const S)
      (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) =
    positive_sphereRightConeProj m ≫ SSet.yonedaEquiv.symm (overVertexEdgeStruct S v).edge := by
  have hconst : (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hconst, overcategoryJoinDiagram_comp, positive_sphereRightConeProj, Category.assoc]
  congr 1
  dsimp only [overcategoryJoinDiagram]
  rw [← simplicialOvercategoryVertexEquiv_apply_val]
  change _ = (simplicialJoinStdIso 0 0).hom ≫
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge S v))
  rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]

/-- Restricting a cone `r : Δ[0] ⋆ (∂Δ[m+3] ⋆ Δ[0]) ⟶ X` on `p_L ≫ f` to the cone point `v_L`
yields a vertex of `X_{/S}` (where `S = f(1)`). -/
private def positive_rightConeSliceVertex {X : SSet.{u + 1}} {m : ℕ} {S : X _⦋0⦌}
    {d : positive_sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r = d) : (sliceAt X S) _⦋0⦌ :=
  (simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m))
    (by
      rw [SSet.const_comp, hd])).app (op ⦋0⦌) (coneSliceVertex r hr)

set_option backward.isDefEq.respectTransparency false in
/-- For `r = overcategoryAmbientCone (const S) q` where `q : Δ[0] ⋆ ∂Δ[m+3] ⟶ X_{/S}`,
`positive_rightConeSliceVertex` recovers `limitConeApex q` in `X_{/S}`! -/
private theorem positive_rightConeSliceVertex_overcategoryAmbientCone {X : SSet.{u + 1}} {m : ℕ}
    {S : X _⦋0⦌} {v : (sliceAt X S) _⦋0⦌}
    (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) :
    have hd : (overcategoryJoinDiagram (SSet.const S) (SSet.const v :
        (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S)).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S := by
      have h1 : (SSet.const (positive_sphereRightConeVertex m) :
          (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone m) ≫
          overcategoryJoinDiagram (SSet.const S)
            (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) =
          SSet.const S := by
        rw [positive_const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
      exact h2
    have hr : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const S) q =
        overcategoryJoinDiagram (SSet.const S) (SSet.const v) := by
      rw [simplicialJoinInr_overcategoryAmbientCone, hq]
    positive_rightConeSliceVertex hd hr = limitConeApex q := by
  intro hd hr
  apply (simplicialOvercategoryVertexEquiv (SSet.const S)).injective
  apply Subtype.ext
  dsimp only [positive_rightConeSliceVertex]
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex, Equiv.apply_symm_apply]
  dsimp only
  rw [overcategoryAmbientCone_eq, positive_const_sphereRightConeVertex]
  change (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          simplicialJoinInr (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv) ≫
      overcategoryJoinDiagram (SSet.const S) q = _
  have hassoc : simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        simplicialJoinInr (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv =
      simplicialJoinBifunctor.map
        (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinAssociator
      (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator _ _ _).symm
  rw [hassoc]
  change simplicialJoinBifunctor.map
      (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫ overcategoryJoinDiagram (SSet.const S) q = _
  rw [← overcategoryJoinDiagram_comp, simplicialOvercategoryVertexEquiv_apply_val]
  dsimp only [overcategoryJoinDiagram, limitConeApex]
  rw [Equiv.symm_apply_apply]

/-- Canonical isomorphism `positive_rightConeSliceVertex hd₁ hr₁ ≅ positive_rightConeSliceVertex hd₂ hr₂` in `h(X_{/S})`
between two limit cones `r₁, r₂` on the same diagram `d : positive_sphereRightCone m ⟶ X`. -/
private def positive_rightConeSliceIso {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S : X _⦋0⦌}
    {d : positive_sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
    {r₁ r₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d) (hlim₁ : IsLimitDiagram r₁)
    (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d) (hlim₂ : IsLimitDiagram r₂) :
    HomotopyCategory.mk (positive_rightConeSliceVertex hd hr₁) ≅
      HomotopyCategory.mk (positive_rightConeSliceVertex hd hr₂) :=
  (SSet.mapHomotopyCategory (simplicialOvercategoryRestrict
    (SSet.const (positive_sphereRightConeVertex m)) (by rw [SSet.const_comp, hd]))).mapIso
    (limitConeIso hr₁ hlim₁ hr₂ hlim₂)

private theorem positive_rightConeSliceIso_refl {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S : X _⦋0⦌}
    {d : positive_sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r = d) (hlim : IsLimitDiagram r) :
    (positive_rightConeSliceIso hd hr hlim hr hlim).hom = 𝟙 _ := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  let F := SSet.mapHomotopyCategory (simplicialOvercategoryRestrict
    (SSet.const (positive_sphereRightConeVertex m)) (by rw [SSet.const_comp, hd]) :
      simplicialOvercategory d ⟶ sliceAt X S)
  have t := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim hr))).isTerminal_homotopyCategory.some
  have hid : (limitConeIso hr hlim hr hlim).hom = 𝟙 _ := t.hom_ext _ _
  exact (congrArg F.map hid).trans (CategoryTheory.Functor.map_id F (HomotopyCategory.mk (coneSliceVertex r hr)))

private theorem positive_rightConeSliceIso_trans {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S : X _⦋0⦌}
    {d : positive_sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
    {r₁ r₂ r₃ : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d) (hlim₁ : IsLimitDiagram r₁)
    (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d) (hlim₂ : IsLimitDiagram r₂)
    (hr₃ : simplicialJoinInr _ _ ≫ r₃ = d) (hlim₃ : IsLimitDiagram r₃) :
    (positive_rightConeSliceIso hd hr₁ hlim₁ hr₂ hlim₂).hom ≫
        (positive_rightConeSliceIso hd hr₂ hlim₂ hr₃ hlim₃).hom =
      (positive_rightConeSliceIso hd hr₁ hlim₁ hr₃ hlim₃).hom := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  let F := SSet.mapHomotopyCategory (simplicialOvercategoryRestrict
    (SSet.const (positive_sphereRightConeVertex m)) (by rw [SSet.const_comp, hd]) :
      simplicialOvercategory d ⟶ sliceAt X S)
  have t₃ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim₃ hr₃))).isTerminal_homotopyCategory.some
  have hcomp : (limitConeIso hr₁ hlim₁ hr₂ hlim₂).hom ≫ (limitConeIso hr₂ hlim₂ hr₃ hlim₃).hom =
      (limitConeIso hr₁ hlim₁ hr₃ hlim₃).hom := t₃.hom_ext _ _
  exact (CategoryTheory.Functor.map_comp F (limitConeIso hr₁ hlim₁ hr₂ hlim₂).hom
    (limitConeIso hr₂ hlim₂ hr₃ hlim₃).hom).symm.trans (congrArg F.map hcomp)

/-- Given a `1`-simplex `sArr : Δ[1] ⟶ Fun(Δ¹, X)` (a square in `X` from `f₀` to `f₁` over
`e : Edge S Y`), its transposed diagram `positive_sphereRightCone m ⟶ Fun(Δ¹, X)` has endpoints
`p_L ≫ f₀` and `p_L ≫ f₁`. -/
private def positive_arrowEdgeRightDiagram {X : SSet.{u + 1}} (m : ℕ)
    (sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    positive_sphereRightCone.{u} m ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  positive_sphereRightConeProj m ≫ curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr)

private theorem positive_arrowEdgeRightDiagram_eval {X : SSet.{u + 1}} (m : ℕ)
    (sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) (i : Fin 2) :
    positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i =
      positive_sphereRightConeProj m ≫
        SSet.yonedaEquiv.symm (arrowVertexEdge (sArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge := by
  dsimp only [positive_arrowEdgeRightDiagram]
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

private abbrev positive_rightConeEval {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (positive_sphereRightConeVertex m)) ≫ R

private abbrev positive_rightConeArr {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry (positive_rightConeEval R))

private theorem positive_rightConeArr_target {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr) :
    positive_rightConeArr R ≫ arrowEndpoint X 1 = 𝟙 Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [Category.id_comp, positive_rightConeArr, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have hbraid : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) 1 ≫
      (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_zero_eq_const,
        SSet.comp_const]
  rw [← Category.assoc, hbraid, Category.assoc, ← uncurry_natural_left]
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ positive_rightConeEval R =
      stdSimplex.δ (0 : Fin 2) ≫
        curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr) := by
    dsimp only [positive_rightConeEval]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [← simplicialJoinInr_zero_zero_comp_stdIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, h1, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hR,
      positive_arrowEdgeRightDiagram, ← Category.assoc, positive_sphereRightCone_const_vertex_comp_proj]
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

private theorem positive_rightConeArr_vertex {X : SSet.{u + 1}} {m : ℕ}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr)
    (i : Fin 2) {Z : X _⦋0⦌}
    (hd : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = Z) :
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ positive_rightConeArr R =
    SSet.yonedaEquiv.symm ((overcategoryArrow (SSet.const Z)).app (op ⦋0⦌)
      (positive_rightConeSliceVertex hd (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by
        rw [← Category.assoc, hR]))) := by
  apply SSet.yonedaEquiv.injective
  apply (arrowVertexEquiv X).injective
  rw [Equiv.apply_symm_apply]
  have hRHS : arrowVertexEquiv X ((overcategoryArrow (SSet.const Z)).app (op ⦋0⦌)
      (positive_rightConeSliceVertex hd (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by
        rw [← Category.assoc, hR]))) = positive_rightConeEval R ≫ arrowEndpoint X i := by
    apply SSet.yonedaEquiv.injective
    change (arrowVertexEdge ((overcategoryArrow (SSet.const Z)).app (op ⦋0⦌) _)).edge = _
    rw [arrowVertexEdge_overcategoryArrow]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge Z _)) = _
    rw [Equiv.symm_apply_apply, overVertexEdge]
    dsimp only [positive_rightConeSliceVertex]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    dsimp only [positive_rightConeEval]
    simp only [Category.assoc]
  rw [hRHS]
  have hLHS : arrowVertexEquiv X (SSet.yonedaEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ positive_rightConeArr R)) =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          positive_rightConeArr R) := by
    have h1 : SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          positive_rightConeArr R)) =
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          positive_rightConeArr R := Equiv.symm_apply_apply _ _
    dsimp only [arrowVertexEquiv, Equiv.trans_apply]
    change lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)) = _
    rw [h1]
  rw [hLHS, uncurry_natural_left, ← Category.assoc]
  dsimp only [positive_rightConeArr]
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
      uncurry (positive_rightConeEval R) = positive_rightConeEval R ≫ arrowEndpoint X i := by
    conv_rhs => rw [← curry_uncurry (positive_rightConeEval R)]
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact h2

/-- Restricting a cone `R : Δ[0] ⋆ positive_sphereRightCone m ⟶ Fun(Δ¹, X)` on `positive_arrowEdgeRightDiagram m sArr`
to `positive_sphereRightConeVertex m` and transposing gives an edge in `ArrowsOver e` between
`positive_rightConeSliceVertex` of `R ≫ arrowEndpoint X 0` and `R ≫ arrowEndpoint X 1`. -/
private def positive_rightConeOverEdgeOfCone {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr)
    (hd₀ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S)
    (hd₁ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = Y) :
    Edge
      ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (positive_rightConeSliceVertex hd₀ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by
          rw [← Category.assoc, hR])))
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (positive_rightConeSliceVertex hd₁ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by
          rw [← Category.assoc, hR]))) := by
  let mArr : (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver e :=
    pullback.lift (positive_rightConeArr R) (𝟙 Δ[1]) (positive_rightConeArr_target hs_tgt hR)
  refine Edge.mk (SSet.yonedaEquiv mArr) ?_ ?_
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, stdSimplex.δ_one_eq_const, positive_rightConeArr_vertex hR 0 hd₀,
        SSet.yonedaEquiv_symm_comp]
      have hsrc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofSource_toArrow e) (op ⦋0⦌))
        (positive_rightConeSliceVertex hd₀ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by
          rw [← Category.assoc, hR]))
      exact congrArg SSet.yonedaEquiv.symm hsrc.symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
      have hsrc : (ArrowsOver.toInterval e).app (op ⦋0⦌)
          ((ArrowsOver.ofSource e).app (op ⦋0⦌)
            (positive_rightConeSliceVertex hd₀ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by
              rw [← Category.assoc, hR]))) = stdSimplex.obj₀Equiv.symm 0 :=
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofSource_toInterval e) (op ⦋0⦌)) _).trans
          (const_app_zero _ _)
      change stdSimplex.δ (1 : Fin 2) = SSet.yonedaEquiv.symm _
      rw [hsrc, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_one_eq_const]
  · apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_fst, stdSimplex.δ_zero_eq_const, positive_rightConeArr_vertex hR 1 hd₁,
        SSet.yonedaEquiv_symm_comp]
      have htgt := ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow e) (op ⦋0⦌))
        (positive_rightConeSliceVertex hd₁ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by
          rw [← Category.assoc, hR]))
      exact congrArg SSet.yonedaEquiv.symm htgt.symm
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.assoc,
        pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_comp]
      have htgt : (ArrowsOver.toInterval e).app (op ⦋0⦌)
          ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
            (positive_rightConeSliceVertex hd₁ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by
              rw [← Category.assoc, hR]))) = stdSimplex.obj₀Equiv.symm 1 :=
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOver.ofTarget_toInterval e) (op ⦋0⦌)) _).trans
          (const_app_zero _ _)
      change stdSimplex.δ (0 : Fin 2) = SSet.yonedaEquiv.symm _
      rw [htgt, SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const]

private theorem positive_arrowEdgeRightDiagram_vertex {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge) :
    (positive_arrowEdgeRightDiagram m sArr).app (op ⦋0⦌) (positive_sphereRightConeVertex m) =
      LeanFormalizations.Quasicategories.arrowVertexOfEdge e := by
  apply (arrowVertexEquiv X).injective
  have h1 : (SSet.const (positive_sphereRightConeVertex m) : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone m) ≫
      positive_arrowEdgeRightDiagram m sArr =
      stdSimplex.δ (0 : Fin 2) ≫ curry ((β_ Δ[1] Δ[1]).hom ≫ uncurry sArr) := by
    dsimp only [positive_arrowEdgeRightDiagram]
    rw [← Category.assoc, positive_sphereRightCone_const_vertex_comp_proj]
  have h2 : (positive_arrowEdgeRightDiagram m sArr).app (op ⦋0⦌) (positive_sphereRightConeVertex m) =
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

private theorem positive_rightConeOverEdgeOfCone_side_vertex {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌}
    {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    (i : Fin 2) {Z : X _⦋0⦌}
    (hdZ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = Z)
    (hEv : (arrowEndpoint X i).app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) = Z)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr) :
    let restArr : simplicialOvercategory (positive_arrowEdgeRightDiagram m sArr) ⟶
        BandedGerbeEMAdapter.arrowSlice e :=
      simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m))
        (by rw [SSet.const_comp, positive_arrowEdgeRightDiagram_vertex hs_tgt])
    let G : BandedGerbeEMAdapter.arrowSlice e ⟶ sliceAt X Z :=
      pointSliceMap (arrowEndpoint X i) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hEv)).hom
    G.app (op ⦋0⦌) (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) =
      positive_rightConeSliceVertex hdZ (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by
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
  dsimp only [G, restArr, positive_rightConeSliceVertex, pointSliceMap]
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

private theorem positive_rightConeOverEdgeOfCone_edge_eq {X : SSet.{u + 1}} {m : ℕ} {S Y : X _⦋0⦌}
    {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    (hd₀ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = S)
    (hd₁ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = Y)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr) :
    let restArr : simplicialOvercategory (positive_arrowEdgeRightDiagram m sArr) ⟶
        BandedGerbeEMAdapter.arrowSlice e :=
      simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m))
        (by rw [SSet.const_comp, positive_arrowEdgeRightDiagram_vertex hs_tgt])
    (BandedGerbeEMAdapter.arrowSliceEdge e (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))).edge =
    (positive_rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁).edge := by
  intro restArr
  apply SSet.yonedaEquiv.symm.injective
  have h1 : SSet.yonedaEquiv.symm (BandedGerbeEMAdapter.arrowSliceEdge e
      (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))).edge =
      IntervalCorrespondence.intervalEdge (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) ≫
        BandedGerbeEMAdapter.arrowSliceNatural e :=
    Equiv.symm_apply_apply _ _
  have h2 : SSet.yonedaEquiv.symm (positive_rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁).edge =
      pullback.lift (positive_rightConeArr R) (𝟙 Δ[1]) (positive_rightConeArr_target hs_tgt hR) := by
    dsimp only [positive_rightConeOverEdgeOfCone]
    exact Equiv.symm_apply_apply _ _
  rw [h1, h2]
  apply pullback.hom_ext
  · rw [Category.assoc, BandedGerbeEMAdapter.arrowSliceNatural, pullback.lift_fst,
      pullback.lift_fst, BandedGerbeEMAdapter.swapArrow, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, positive_rightConeArr, uncurry_curry, ← Category.assoc]
    have hcone : positive_rightConeEval R =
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
      change SSet.yonedaEquiv (positive_rightConeEval R) = (arrowVertexEdge ((overcategoryArrow _).app (op ⦋0⦌)
        (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)))).edge
      rw [arrowVertexEdge_overcategoryArrow]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      change positive_rightConeEval R = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge _ _))
      rw [Equiv.symm_apply_apply, overVertexEdge]
      dsimp only [restArr, positive_rightConeEval]
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        coneSliceVertex, Equiv.apply_symm_apply]
    have h4 : uncurry (positive_rightConeEval R) =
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

set_option maxHeartbeats 8000000 in
/-- Two limit cones `R₁, R₂` on `positive_arrowEdgeRightDiagram m sArr` induce the same morphism in
`h(ArrowsOver e)` after conjugating by `positive_rightConeSliceIso`. -/
private theorem positive_rightConeOverEdgeOfCone_natural {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    (hd₀ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S)
    (hd₁ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = Y)
    {R₁ R₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR₁ : simplicialJoinInr _ _ ≫ R₁ = positive_arrowEdgeRightDiagram m sArr)
    (hlim₁ : IsLimitDiagram R₁)
    (hlim₁₀ : IsLimitDiagram (R₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (R₁ ≫ arrowEndpoint X 1))
    (hR₂ : simplicialJoinInr _ _ ≫ R₂ = positive_arrowEdgeRightDiagram m sArr)
    (hlim₂ : IsLimitDiagram R₂)
    (hlim₂₀ : IsLimitDiagram (R₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (R₂ ≫ arrowEndpoint X 1)) :
    homMk (positive_rightConeOverEdgeOfCone hs_tgt hR₁ hd₀ hd₁) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e)
          (positive_rightConeSliceIso hd₁
            (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR₁])
            hlim₁₁
            (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR₂])
            hlim₂₁).hom =
      homotopyCategoryMap (ArrowsOver.ofSource e)
          (positive_rightConeSliceIso hd₀
            (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₁])
            hlim₁₀
            (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₂])
            hlim₂₀).hom ≫
        homMk (positive_rightConeOverEdgeOfCone hs_tgt hR₂ hd₀ hd₁) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let d := positive_arrowEdgeRightDiagram m sArr
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (d ≫ arrowEndpoint X 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (d ≫ arrowEndpoint X 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨em, hem⟩ : ∃ em : Edge (coneSliceVertex R₁ hR₁) (coneSliceVertex R₂ hR₂),
      homMk em = (limitConeIso hR₁ hlim₁ hR₂ hlim₂).hom :=
    exists_edge_of_homotopyCategory_hom (limitConeIso hR₁ hlim₁ hR₂ hlim₂).hom
  let restArr : simplicialOvercategory d ⟶ BandedGerbeEMAdapter.arrowSlice e :=
    simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m))
      (by rw [SSet.const_comp, positive_arrowEdgeRightDiagram_vertex hs_tgt])
  let σAS := em.map restArr
  have hNat := BandedGerbeEMAdapter.arrowSliceEdge_naturality e σAS
  have hSide (i : Fin 2) {Z : X _⦋0⦌}
      (hdZ : (d ≫ arrowEndpoint X i).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
      (hEv : (arrowEndpoint X i).app (op ⦋0⦌)
          (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) = Z)
      (hl₁ : IsLimitDiagram (R₁ ≫ arrowEndpoint X i))
      (hl₂ : IsLimitDiagram (R₂ ≫ arrowEndpoint X i)) :
      let G : BandedGerbeEMAdapter.arrowSlice e ⟶ sliceAt X Z :=
        pointSliceMap (arrowEndpoint X i) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
          (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
            hEv)).hom
      homMk ((σAS.map G).ofEq
          (positive_rightConeOverEdgeOfCone_side_vertex hs_tgt i hdZ hEv hR₁)
          (positive_rightConeOverEdgeOfCone_side_vertex hs_tgt i hdZ hEv hR₂)) =
        (positive_rightConeSliceIso hdZ
          (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR₁])
          hl₁
          (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR₂])
          hl₂).hom := by
    intro G
    let post : simplicialOvercategory d ⟶ simplicialOvercategory (d ≫ arrowEndpoint X i) :=
      simplicialOvercategoryChange d (𝟙 _) (arrowEndpoint X i) (Category.id_comp _)
    let restZ : simplicialOvercategory (d ≫ arrowEndpoint X i) ⟶ sliceAt X Z :=
      simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m))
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
        ← Category.id_comp (simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m)) _),
        simplicialOvercategoryHomEquiv_restrict,
        ← Category.id_comp (simplicialOvercategoryChange d (𝟙 _) (arrowEndpoint X i) _),
        simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.assoc]
    have hPostV (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ Arr)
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
    have hMap : (positive_rightConeSliceIso hdZ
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
  exact hKey _ _ _ _ _ _ (positive_rightConeOverEdgeOfCone_edge_eq hs_tgt hd₀ hd₁ hR₁)
    _ _ (positive_rightConeOverEdgeOfCone_edge_eq hs_tgt hd₀ hd₁ hR₂) _ _ hNat

set_option maxHeartbeats 8000000 in
/-- **Identity law for `positive_rightConeOverEdgeOfCone`:** for a constant `1`-simplex
`sArr = const (overcategoryArrow (const S) v)` over `Edge.id S` and any cone `r` on
`overcategoryJoinDiagram (const S) (const v)`, the constant arrow cone `R = r ≫ constArrow X`
gives `idArrowOverId S (positive_rightConeSliceVertex ... r)`! -/
private theorem positive_rightConeOverEdgeOfCone_id {X : SSet.{u + 1}} {m : ℕ} {S : X _⦋0⦌}
    (v : (sliceAt X S) _⦋0⦌)
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r =
      overcategoryJoinDiagram (SSet.const S)
        (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S)) :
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
    have hR : simplicialJoinInr _ _ ≫ (r ≫ constArrow X) = positive_arrowEdgeRightDiagram m sArr := by
      rw [← Category.assoc, hr, positive_overcategoryJoinDiagram_const_eq, positive_arrowEdgeRightDiagram,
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
    have hd (i : Fin 2) : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S := by
      have h1 : positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i =
          overcategoryJoinDiagram (SSet.const S)
            (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) := by
        rw [← hR, Category.assoc, Category.assoc, constArrow_comp_arrowEndpoint, Category.comp_id, hr]
      rw [h1]
      have h2 : (SSet.const (positive_sphereRightConeVertex m) :
          (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone m) ≫
          overcategoryJoinDiagram (SSet.const S)
            (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S) = SSet.const S := by
        rw [positive_const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
      have h3 := congrArg SSet.yonedaEquiv h2
      rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
    (positive_rightConeOverEdgeOfCone hs_tgt hR (hd 0) (hd 1)).edge =
      (idArrowOverId S (positive_rightConeSliceVertex (hd 0)
        (show simplicialJoinInr _ _ ≫ ((r ≫ constArrow X) ≫ arrowEndpoint X 0) = _ by
          rw [← Category.assoc, hR]))).edge := by
  intro sArr hs_tgt hR hd
  apply SSet.yonedaEquiv.symm.injective
  have h1 : SSet.yonedaEquiv.symm (positive_rightConeOverEdgeOfCone hs_tgt hR (hd 0) (hd 1)).edge =
      pullback.lift (positive_rightConeArr (r ≫ constArrow X)) (𝟙 Δ[1]) (positive_rightConeArr_target hs_tgt hR) := by
    dsimp only [positive_rightConeOverEdgeOfCone]
    exact Equiv.symm_apply_apply _ _
  rw [h1, yonedaEquiv_symm_idArrowOverId, constOverId]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, lift_fst_assoc, SSet.const_comp]
    apply uncurry_injective
    rw [positive_rightConeArr, uncurry_curry]
    have heval : positive_rightConeEval (r ≫ constArrow X) =
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (positive_sphereRightConeVertex m)) ≫ r) ≫
          constArrow X := by
      simp only [positive_rightConeEval, Category.assoc]
    rw [heval]
    dsimp only [constArrow]
    rw [← curry_natural_left, uncurry_curry, whiskerLeft_snd]
    have hbraid_snd : (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
        snd (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) =
        fst (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) := by simp
    rw [← Category.assoc, hbraid_snd]
    have hr0 : simplicialJoinInr _ _ ≫ ((r ≫ constArrow X) ≫ arrowEndpoint X 0) =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by
      rw [← Category.assoc, hR]
    have hRHS : uncurry (SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        (positive_rightConeSliceVertex (hd 0) hr0))) =
        fst (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (positive_sphereRightConeVertex m)) ≫ r) := by
      have h2 : (SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
          (positive_rightConeSliceVertex (hd 0) hr0)) : (Δ[1] : SSet.{u + 1}) ⟶ _) =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫
            SSet.yonedaEquiv.symm ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
              (positive_rightConeSliceVertex (hd 0) hr0)) := by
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
      dsimp only [positive_rightConeSliceVertex]
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        coneSliceVertex, Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc r, constArrow_comp_arrowEndpoint, Category.comp_id]
    exact hRHS.symm
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, lift_snd]

private theorem positive_triangleFace_comp_arrowEndpoint_eq (X : SSet.{u + 1}) (k : Fin 3) (i : Fin 2)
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

private abbrev positive_rightConeCompEval {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj X :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (positive_sphereRightConeVertex m)) ≫ R

private abbrev positive_rightConeCompArr {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X) :
    (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[2] : SSet.{u + 1})).hom ≫ uncurry (positive_rightConeCompEval R))

private theorem positive_rightConeCompArr_target {X : SSet.{u + 1}} {m : ℕ}
    {S₀ S₁ S₂ : X _⦋0⦌} {e₁ : Edge S₀ S₁} {e₂ : Edge S₁ S₂} {e₁₂ : Edge S₀ S₂}
    (αBase : Edge.CompStruct e₁ e₂ e₁₂)
    {σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hσ_tgt : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm αBase.simplex)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R =
      positive_sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ)) :
    positive_rightConeCompArr R ≫ arrowEndpoint X 1 = 𝟙 Δ[2] ≫ SSet.yonedaEquiv.symm αBase.simplex := by
  rw [Category.id_comp, positive_rightConeCompArr, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have hbraid : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[2] : SSet.{u + 1})) 1 ≫
      (β_ (Δ[1] : SSet.{u + 1}) (Δ[2] : SSet.{u + 1})).hom =
      lift (𝟙 (Δ[2] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        ((Δ[2] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_zero_eq_const,
        SSet.comp_const]
  rw [← Category.assoc, hbraid, Category.assoc, ← uncurry_natural_left]
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ positive_rightConeCompEval R =
      stdSimplex.δ (0 : Fin 2) ≫
        curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ) := by
    dsimp only [positive_rightConeCompEval]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [← simplicialJoinInr_zero_zero_comp_stdIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, h1, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hR,
      ← Category.assoc, positive_sphereRightCone_const_vertex_comp_proj]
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

private theorem positive_rightConeCompArr_face {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X) (k : Fin 3) :
    stdSimplex.δ k ≫ positive_rightConeCompArr R = positive_rightConeArr (R ≫ triangleFace X k) := by
  apply uncurry_injective
  rw [positive_rightConeCompArr, uncurry_natural_left, uncurry_curry, positive_rightConeArr, uncurry_curry,
    ← Category.assoc]
  have h1 : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ k) ≫ (β_ Δ[1] Δ[2]).hom =
      (β_ Δ[1] Δ[1]).hom ≫ (stdSimplex.δ k ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1, Category.assoc, ← uncurry_comp_triangleFace]
  simp only [positive_rightConeCompEval, positive_rightConeEval, Category.assoc]

private theorem positive_exists_arrowEdgeRightCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    ∃ R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj X,
      simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr ∧
      IsLimitDiagram R ∧
      IsLimitDiagram (R ≫ arrowEndpoint X 0) ∧
      IsLimitDiagram (R ≫ arrowEndpoint X 1) := by
  have : (positive_sphereRightCone.{u} m).Finite := finite_rightCone_local _
  obtain ⟨R, hR, hlim, hpt⟩ := exists_pointwiseLimitDiagram (positive_arrowEdgeRightDiagram m sArr)
    fun a ↦ hX.connectivityAmbient.exists_isLimitDiagram (positive_sphereRightCone m) _
  refine ⟨R, hR, hlim, ?_, ?_⟩
  · rw [← evalAtVertex_eq_arrowEndpoint X 0]; exact hpt (stdSimplex.obj₀Equiv.symm 0)
  · rw [← evalAtVertex_eq_arrowEndpoint X 1]; exact hpt (stdSimplex.obj₀Equiv.symm 1)

private theorem positive_exists_triangleRightCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    ∃ R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
        (ihom (Δ[2] : SSet.{u + 1})).obj X,
      simplicialJoinInr _ _ ≫ R =
        positive_sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ) ∧
      ∀ k : Fin 3, IsLimitDiagram (R ≫ triangleFace X k) ∧
        IsLimitDiagram ((R ≫ triangleFace X k) ≫ arrowEndpoint X 0) ∧
        IsLimitDiagram ((R ≫ triangleFace X k) ≫ arrowEndpoint X 1) := by
  have : (positive_sphereRightCone.{u} m).Finite := finite_rightCone_local _
  let d := positive_sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ)
  obtain ⟨R, hR, _, hpt⟩ := exists_pointwiseLimitDiagram d
    fun a ↦ hX.connectivityAmbient.exists_isLimitDiagram (positive_sphereRightCone m) _
  refine ⟨R, hR, fun k ↦ ?_⟩
  have hface_pt (i : Fin 2) : IsLimitDiagram ((R ≫ triangleFace X k) ≫ arrowEndpoint X i) := by
    change IsLimitDiagram (R ≫ (triangleFace X k ≫ arrowEndpoint X i))
    rw [positive_triangleFace_comp_arrowEndpoint_eq X k i ((SimplexCategory.δ k).toOrderHom i) rfl]
    exact hpt (stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ k).toOrderHom i))
  refine ⟨isLimitDiagram_functor_of_pointwise (R ≫ triangleFace X k) fun a ↦ ?_,
    hface_pt 0, hface_pt 1⟩
  have ha : a = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv a) :=
    (stdSimplex.obj₀Equiv.symm_apply_apply a).symm
  rw [ha, evalAtVertex_eq_arrowEndpoint]
  exact hface_pt (stdSimplex.obj₀Equiv a)


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem positive_rightConeSliceVertex_eq {X : SSet.{u + 1}} {m : ℕ}
    {Z : X _⦋0⦌} {d₁ d₂ : positive_sphereRightCone.{u} m ⟶ X} (hdEq : d₁ = d₂)
    (hZ₁ : d₁.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
    (hZ₂ : d₂.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
    {r₁ r₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d₁) (hr₂ : simplicialJoinInr _ _ ≫ r₂ = d₂)
    (hrEq : r₁ = r₂) :
    positive_rightConeSliceVertex hZ₁ hr₁ = positive_rightConeSliceVertex hZ₂ hr₂ := by
  subst hdEq hrEq; rfl


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 3200000

set_option maxHeartbeats 1200000 in
/-- **Composition law for `positive_rightConeOverEdgeOfCone`:** for any `2`-simplex `σ : Δ[2] ⟶ Fun(Δ¹, X)`
covering a composition triangle `αBase : Edge.CompStruct e₁ e₂ e₁₂` in `X`, a pointwise limit cone
`R : Δ[0] ⋆ positive_sphereRightCone m ⟶ Fun(Δ[2], X)` on the transposed diagram yields a `2`-simplex in
`ArrowsOverTriangle αBase` witnessing `map₀₁ (face 2) ≫ map₁₂ (face 0) = map₀₂ (face 1)`. -/
private theorem positive_rightConeOverEdgeOfCone_comp {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {S₀ S₁ S₂ : X _⦋0⦌} {e₁ : Edge S₀ S₁} {e₂ : Edge S₁ S₂} {e₁₂ : Edge S₀ S₂}
    (αBase : Edge.CompStruct e₁ e₂ e₁₂)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hσ_tgt : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm αBase.simplex)
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X)
    (hR : simplicialJoinInr _ _ ≫ R =
      positive_sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ))
    (hd₀ : (positive_arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S₀)
    (hd₁ : (positive_arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S₁)
    (hd₂ : (positive_arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S₂) :
    have hs_tgt (k : Fin 3) {a b : X _⦋0⦌} {ek : Edge a b}
        (hk : stdSimplex.δ k ≫ SSet.yonedaEquiv.symm αBase.simplex = SSet.yonedaEquiv.symm ek.edge) :
        (stdSimplex.δ k ≫ σ) ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm ek.edge := by
      rw [Category.assoc, hσ_tgt, hk]
    have hRface (k : Fin 3) :
        simplicialJoinInr _ _ ≫ (R ≫ triangleFace X k) =
          positive_arrowEdgeRightDiagram m (stdSimplex.δ k ≫ σ) := by
      rw [← Category.assoc, hR, Category.assoc, positive_arrowEdgeRightDiagram]
      congr 1
    have hFaceEnd {k₁ k₂ : Fin 3} {i₁ i₂ : Fin 2} {v : Fin 3}
        (h1 : (SimplexCategory.δ k₁).toOrderHom i₁ = v)
        (h2 : (SimplexCategory.δ k₂).toOrderHom i₂ = v) :
        triangleFace X k₁ ≫ arrowEndpoint X i₁ = triangleFace X k₂ ≫ arrowEndpoint X i₂ :=
      (positive_triangleFace_comp_arrowEndpoint_eq X k₁ i₁ v h1).trans
        (positive_triangleFace_comp_arrowEndpoint_eq X k₂ i₂ v h2).symm
    have hd₁' : (positive_arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S₁ := by
      have hcomm : positive_arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
          positive_arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 := by
        rw [← hRface 0, ← hRface 2, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          hFaceEnd (k₁ := 0) (k₂ := 2) (i₁ := 0) (i₂ := 1) (v := 1) (by decide) (by decide)]
      rw [hcomm]; exact hd₁
    have hd₀' : (positive_arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S₀ := by
      have hcomm : positive_arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
          positive_arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 := by
        rw [← hRface 1, ← hRface 2, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          hFaceEnd (k₁ := 1) (k₂ := 2) (i₁ := 0) (i₂ := 0) (v := 0) (by decide) (by decide)]
      rw [hcomm]; exact hd₀
    have hd₂' : (positive_arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S₂ := by
      have hcomm : positive_arrowEdgeRightDiagram m (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
          positive_arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 := by
        rw [← hRface 1, ← hRface 0, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          hFaceEnd (k₁ := 1) (k₂ := 0) (i₁ := 1) (i₂ := 1) (v := 2) (by decide) (by decide)]
      rw [hcomm]; exact hd₂
    have hvEq {Z : X _⦋0⦌} {k₁ k₂ : Fin 3} {i₁ i₂ : Fin 2} {v : Fin 3}
        (h1 : (SimplexCategory.δ k₁).toOrderHom i₁ = v)
        (h2 : (SimplexCategory.δ k₂).toOrderHom i₂ = v)
        (hA : (positive_arrowEdgeRightDiagram m (stdSimplex.δ k₁ ≫ σ) ≫ arrowEndpoint X i₁).app (op ⦋0⦌)
          (positive_sphereRightConeVertex m) = Z)
        (hB : (positive_arrowEdgeRightDiagram m (stdSimplex.δ k₂ ≫ σ) ≫ arrowEndpoint X i₂).app (op ⦋0⦌)
          (positive_sphereRightConeVertex m) = Z) :
        positive_rightConeSliceVertex hA (show simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X k₁) ≫ arrowEndpoint X i₁) = _ by
            rw [← Category.assoc, hRface k₁]) =
        positive_rightConeSliceVertex hB (show simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X k₂) ≫ arrowEndpoint X i₂) = _ by
            rw [← Category.assoc, hRface k₂]) := by
      apply (simplicialOvercategoryVertexEquiv (SSet.const Z)).injective
      apply Subtype.ext
      dsimp only [positive_rightConeSliceVertex]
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
        (homMk (positive_rightConeOverEdgeOfCone (hs_tgt 2 (ArrowsOverTriangle.δ₂_comp_simplex αBase))
          (hRface 2) hd₀ hd₁)) ≫
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₁ αBase).app (op ⦋0⦌) v)) hv₁) ≫
      ArrowsOverTriangle.map₁₂ αBase
        (homMk (positive_rightConeOverEdgeOfCone (hs_tgt 0 (ArrowsOverTriangle.δ₀_comp_simplex αBase))
          (hRface 0) hd₁' hd₂)) =
    eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₀ αBase).app (op ⦋0⦌) v)) hv₀) ≫
      ArrowsOverTriangle.map₀₂ αBase
        (homMk (positive_rightConeOverEdgeOfCone (hs_tgt 1 (ArrowsOverTriangle.δ₁_comp_simplex αBase))
          (hRface 1) hd₀' hd₂')) ≫
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOverTriangle.ofVertex₂ αBase).app (op ⦋0⦌) v)) hv₂.symm) := by
  intro hs_tgt hRface hFaceEnd hd₁' hd₀' hd₂' hvEq hv₀ hv₁ hv₂
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOverTriangle αBase :=
    pullback.lift (positive_rightConeCompArr R) (𝟙 Δ[2]) (positive_rightConeCompArr_target αBase hσ_tgt hR)
  have hτ2 : (ArrowsOverTriangle αBase).δ 2 (SSet.yonedaEquiv τ) =
      ((positive_rightConeOverEdgeOfCone (hs_tgt 2 (ArrowsOverTriangle.δ₂_comp_simplex αBase))
        (hRface 2) hd₀ hd₁).map (ArrowsOverTriangle.ofEdge₀₁ αBase)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp]
    dsimp only [positive_rightConeOverEdgeOfCone]
    change stdSimplex.δ 2 ≫ τ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ArrowsOverTriangle.ofEdge₀₁_toArrow,
        pullback.lift_fst, positive_rightConeCompArr_face]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₁_toTriangle, pullback.lift_snd_assoc, Category.id_comp]
  have hτ0 : (ArrowsOverTriangle αBase).δ 0 (SSet.yonedaEquiv τ) =
      ((positive_rightConeOverEdgeOfCone (hs_tgt 0 (ArrowsOverTriangle.δ₀_comp_simplex αBase))
        (hRface 0) hd₁' hd₂).map (ArrowsOverTriangle.ofEdge₁₂ αBase)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp]
    dsimp only [positive_rightConeOverEdgeOfCone]
    change stdSimplex.δ 0 ≫ τ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ArrowsOverTriangle.ofEdge₁₂_toArrow,
        pullback.lift_fst, positive_rightConeCompArr_face]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₁₂_toTriangle, pullback.lift_snd_assoc, Category.id_comp]
  have hτ1 : (ArrowsOverTriangle αBase).δ 1 (SSet.yonedaEquiv τ) =
      ((positive_rightConeOverEdgeOfCone (hs_tgt 1 (ArrowsOverTriangle.δ₁_comp_simplex αBase))
        (hRface 1) hd₀' hd₂').map (ArrowsOverTriangle.ofEdge₀₂ αBase)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp]
    dsimp only [positive_rightConeOverEdgeOfCone]
    change stdSimplex.δ 1 ≫ τ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ArrowsOverTriangle.ofEdge₀₂_toArrow,
        pullback.lift_fst, positive_rightConeCompArr_face]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₂_toTriangle, pullback.lift_snd_assoc, Category.id_comp]
  let e₀₁ := ((positive_rightConeOverEdgeOfCone (hs_tgt 2 (ArrowsOverTriangle.δ₂_comp_simplex αBase))
      (hRface 2) hd₀ hd₁).map (ArrowsOverTriangle.ofEdge₀₁ αBase)).ofEq
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ αBase) (op ⦋0⦌)) _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ αBase) (op ⦋0⦌)) _)
  let e₁₂ := ((positive_rightConeOverEdgeOfCone (hs_tgt 0 (ArrowsOverTriangle.δ₀_comp_simplex αBase))
      (hRface 0) hd₁' hd₂).map (ArrowsOverTriangle.ofEdge₁₂ αBase)).ofEq
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ αBase) (op ⦋0⦌)) _).trans
      (congrArg ((ArrowsOverTriangle.ofVertex₁ αBase).app (op ⦋0⦌)) hv₁.symm))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ αBase) (op ⦋0⦌)) _)
  let e₀₂ := ((positive_rightConeOverEdgeOfCone (hs_tgt 1 (ArrowsOverTriangle.δ₁_comp_simplex αBase))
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


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private def positive_rightConeComparisonFromSlice {X : SSet.{u + 1}} [X.Quasicategory]
    {m : ℕ} {Z : X _⦋0⦌} {v : (sliceAt X Z) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) (hqLim : IsLimitDiagram q)
    {d : positive_sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
    (hdEq : d = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r = d) (hrLim : IsLimitDiagram r)
    {a : (sliceAt X Z) _⦋0⦌} (ha : limitConeApex q = a) :
    HomotopyCategory.mk a ≅ HomotopyCategory.mk (positive_rightConeSliceVertex hd hr) :=
  have h := show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q = d by
    rw [hdEq, simplicialJoinInr_overcategoryAmbientCone, hq]
  have hv : positive_rightConeSliceVertex hd h = a :=
    (positive_rightConeSliceVertex_eq hdEq hd _ h _ rfl).trans
      ((positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) q hq).trans ha)
  eqToIso (congrArg HomotopyCategory.mk hv.symm) ≪≫ positive_rightConeSliceIso hd h
    ((isLimitDiagram_overcategory_iff (SSet.const Z) q).1 hqLim) hr hrLim

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Comparison of two slice limit cones expressed on their ambient right cones. -/
private theorem positive_limitConeApexIso_eq_rightConeSliceIso {X : SSet.{u + 1}} [X.Quasicategory]
    {m : ℕ} {Z : X _⦋0⦌} {v : (sliceAt X Z) _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const v) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const v) (hlim₂ : IsLimitDiagram q₂)
    {d : positive_sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
    (hEnd : d = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    (hr₁ : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₁ = d)
    (hr₂ : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₂ = d)
    (hv₁ : positive_rightConeSliceVertex hd hr₁ = limitConeApex q₁)
    (hv₂ : positive_rightConeSliceVertex hd hr₂ = limitConeApex q₂) :
    (limitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom =
      eqToHom (congrArg HomotopyCategory.mk hv₁.symm) ≫
        (positive_rightConeSliceIso hd hr₁ ((isLimitDiagram_overcategory_iff (SSet.const Z) q₁).1 hlim₁)
          hr₂ ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hv₂) := by
  let I := (iteratedOvercategoryJoinIso (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)
    (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)).hom
  let dAmb := overcategoryJoinDiagram (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)
    (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
  have : (simplicialOvercategory (SSet.const v : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (simplicialOvercategory dAmb).Quasicategory := quasicategory_simplicialOvercategory _
  have hdAmb : dAmb.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z := by
    dsimp only [dAmb]; rw [← hEnd]; exact hd
  let restZ : simplicialOvercategory dAmb ⟶ sliceAt X Z :=
    simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m))
      (by rw [SSet.const_comp, hdAmb])
  have hI_rest : I ≫ restZ = simplicialOvercategoryProjection (SSet.const v) := by
    have hRest (a : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone.{u} m)
        (ha : a ≫ dAmb = SSet.const Z)
        (h : a = simplicialJoinInr _ _) :
        simplicialOvercategoryRestrict a ha =
          simplicialOvercategoryRestrict (simplicialJoinInr _ _)
            (simplicialJoinInr_overcategoryJoinDiagram (SSet.const Z) (SSet.const v)) := by
      subst a
      rfl
    dsimp only [restZ, I]
    rw [hRest _ _ (positive_const_sphereRightConeVertex m)]
    exact iteratedOvercategoryJoinIso_comp_restrictInr (SSet.const Z) (SSet.const v)
  obtain ⟨em, hem⟩ := exists_edge_of_homMk_target (limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom
  have hIV (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const v) :
      I.app (op ⦋0⦌) (coneSliceVertex q' hq') =
        coneSliceVertex (overcategoryAmbientCone (SSet.const Z) q')
          (by rw [simplicialJoinInr_overcategoryAmbientCone, hq']) :=
    iteratedOvercategoryJoinIso_app_coneSliceVertex (SSet.const Z) q' hq'
  have hTermAmb :
      homMk ((em.map I).ofEq (hIV q₁ hq₁) (hIV q₂ hq₂)) =
      (limitConeIso (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₁ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hq₁])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) q₁).1 hlim₁)
        (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₂ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hq₂])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)).hom := by
    have tA := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2
        (isFinal_coneSliceVertex ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)
          (by rw [simplicialJoinInr_overcategoryAmbientCone, hq₂])))).isTerminal_homotopyCategory.some
    exact tA.hom_ext _ _
  have hPush := congrArg (homotopyCategoryMap restZ) hTermAmb
  have hPushL : homotopyCategoryMap restZ (homMk ((em.map I).ofEq (hIV q₁ hq₁) (hIV q₂ hq₂))) =
      eqToHom (congrArg HomotopyCategory.mk (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) q₁ hq₁)) ≫
      (limitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom ≫
      eqToHom (congrArg HomotopyCategory.mk (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) q₂ hq₂).symm) := by
    rw [homotopyCategoryMap_homMk]
    have hApexEm : (limitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom =
        homMk ((em.map (simplicialOvercategoryProjection _)).ofEq
          (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex q₁ hq₁)
          (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex q₂ hq₂)) := by
      dsimp only [BandedGerbeCompatibility.limitConeApexIso,
        BandedGerbeCompatibility.homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
      rw [← hem, homotopyCategoryMap_homMk, homMk_ofEq_aux]
    rw [hApexEm]
    have hEdge : (((em.map I).ofEq (hIV q₁ hq₁) (hIV q₂ hq₂)).map restZ).edge =
        ((em.map (simplicialOvercategoryProjection _)).ofEq
          (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex q₁ hq₁)
          (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex q₂ hq₂)).edge := by
      change ((I ≫ restZ).app (op ⦋1⦌)) em.edge =
        ((simplicialOvercategoryProjection _).app (op ⦋1⦌)) em.edge
      rw [hI_rest]
    have hEqKey : ∀ {a₁ a₂ b₁ b₂ : (sliceAt X Z) _⦋0⦌}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (f₁ : Edge a₁ b₁) (f₂ : Edge a₂ b₂),
        f₁.edge = f₂.edge →
        homMk f₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk f₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf; subst ha hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hf]
    exact hEqKey (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) q₁ hq₁)
      (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) q₂ hq₂) _ _ hEdge
  rw [hPushL] at hPush
  subst hEnd
  have hPushR : homotopyCategoryMap restZ
      (limitConeIso (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₁ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hq₁])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) q₁).1 hlim₁)
        (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) q₂ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hq₂])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)).hom =
      (positive_rightConeSliceIso hd hr₁ ((isLimitDiagram_overcategory_iff (SSet.const Z) q₁).1 hlim₁)
        hr₂ ((isLimitDiagram_overcategory_iff (SSet.const Z) q₂).1 hlim₂)).hom := rfl
  rw [hPushR] at hPush
  have h2 := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk hv₁.symm) ≫ φ ≫
    eqToHom (congrArg HomotopyCategory.mk hv₂)) hPush
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h2


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem positive_rightConeOverEdge_of_fixedArrowCone {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    (hd₀ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = S)
    (hd₁ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (positive_sphereRightConeVertex m) = Y)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr)
    (hlimR : IsLimitDiagram R)
    (hlimR₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlimR₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1))
    {v₀ : (sliceAt X S) _⦋0⦌} {v₁ : (sliceAt X Y) _⦋0⦌}
    {q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = SSet.const v₀) (hlimq₀ : IsLimitDiagram q₀)
    {q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const v₁) (hlimq₁ : IsLimitDiagram q₁)
    (hEnd₀ : positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const v₀))
    (hEnd₁ : positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const Y) (SSet.const v₁))
    (c : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ FixedArrow e)
    {v_s : (FixedArrow e) _⦋0⦌}
    (hc_base : simplicialJoinInr _ _ ≫ c = SSet.const v_s)
    (hv_s_fst : (pullback.fst (arrowEndpoint ((ihom (Δ[1] : SSet.{u + 1})).obj X) 1)
        (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))).app (op ⦋0⦌) v_s =
      SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) ((ihom (Δ[1] : SSet.{u + 1})).obj X)
        (curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr)))
    (hc₀ : c ≫ fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e) =
      q₀ ≫ overcategoryToFixedTargetArrowFiber (SSet.const S))
    (hc₁ : c ≫ fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e) =
      q₁ ≫ overcategoryToFixedTargetArrowFiber (SSet.const Y)) :
    have h0a : (fixedTargetOfSource e).app (op ⦋0⦌)
        ((fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)).app (op ⦋0⦌)
          (limitConeApex c)) =
        (ArrowsOver.ofSource e).app (op ⦋0⦌) (limitConeApex q₀) := by
      have h1 := congrArg (fun u ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ u)) hc₀
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
      change ((fixedArrowEndpoint e 0 _).app (op ⦋0⦌) (limitConeApex c)) =
        (overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) (limitConeApex q₀) at h1
      rw [h1]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) _
    have h1a : (fixedTargetOfTarget e).app (op ⦋0⦌)
        ((fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)).app (op ⦋0⦌)
          (limitConeApex c)) =
        (ArrowsOver.ofTarget e).app (op ⦋0⦌) (limitConeApex q₁) := by
      have h1 := congrArg (fun u ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ u)) hc₁
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
      change ((fixedArrowEndpoint e 1 _).app (op ⦋0⦌) (limitConeApex c)) =
        (overcategoryToFixedTargetArrowFiber (SSet.const Y)).app (op ⦋0⦌) (limitConeApex q₁) at h1
      rw [h1]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) _
    have hr0_q0 : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const S) q₀ =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by
      rw [hEnd₀, simplicialJoinInr_overcategoryAmbientCone, hq₀]
    have hr1_q1 : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Y) q₁ =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by
      rw [hEnd₁, simplicialJoinInr_overcategoryAmbientCone, hq₁]
    have hv0_eq : positive_rightConeSliceVertex hd₀ hr0_q0 = limitConeApex q₀ := by
      have h := positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) q₀ hq₀
      exact (positive_rightConeSliceVertex_eq hEnd₀ hd₀ _ hr0_q0 _ rfl).trans h
    have hv1_eq : positive_rightConeSliceVertex hd₁ hr1_q1 = limitConeApex q₁ := by
      have h := positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) q₁ hq₁
      exact (positive_rightConeSliceVertex_eq hEnd₁ hd₁ _ hr1_q1 _ rfl).trans h
    homMk ((fixedArrowEdge e (limitConeApex c)).ofEq h0a h1a) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e)
          (eqToHom (congrArg HomotopyCategory.mk hv1_eq.symm) ≫
            (positive_rightConeSliceIso hd₁ hr1_q1
              ((isLimitDiagram_overcategory_iff (SSet.const Y) q₁).1 hlimq₁)
              (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])
              hlimR₁).hom) =
      homotopyCategoryMap (ArrowsOver.ofSource e)
          (eqToHom (congrArg HomotopyCategory.mk hv0_eq.symm) ≫
            (positive_rightConeSliceIso hd₀ hr0_q0
              ((isLimitDiagram_overcategory_iff (SSet.const S) q₀).1 hlimq₀)
              (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])
              hlimR₀).hom) ≫
        homMk (positive_rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁) := by
  intro h0a h1a hr0_q0 hr1_q1 hv0_eq hv1_eq
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let v_e := LeanFormalizations.Quasicategories.arrowVertexOfEdge e
  let : (BandedGerbeEMAdapter.arrowSlice e).Quasicategory := quasicategory_simplicialOvercategory _
  let : (FixedArrow e).Quasicategory := quasicategory_fixedTargetArrowFiber _
  let : (fixedTargetArrowFiber (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_fixedTargetArrowFiber _
  let : (fixedTargetArrowFiber (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_fixedTargetArrowFiber _
  let F_e := overcategoryToFixedTargetArrowFiber (SSet.const v_e)
  let F_S := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let F_Y := overcategoryToFixedTargetArrowFiber (SSet.const Y)
  have hR_inr : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}))
      (Δ[0] : SSet.{u + 1}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator _ _ _).hom ≫ R = SSet.const v_e := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr
        (LeanFormalizations.Quasicategories.simplicialJoin _ _) _ ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator _ _ _).hom ≫ R = SSet.const v_e
    rw [← Category.assoc, simplicialJoinInr_comp_associator_hom, Category.assoc]
    change simplicialJoinInr _ _ ≫ simplicialJoinInr _ _ ≫ R = SSet.const v_e
    rw [hR, ← positive_const_sphereRightConeVertex, SSet.const_comp, positive_arrowEdgeRightDiagram_vertex hs_tgt]
  let R_slice : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      BandedGerbeEMAdapter.arrowSlice e :=
    (simplicialOvercategoryHomEquiv (SSet.const v_e) _).symm ⟨_, hR_inr⟩
  have hR_amb : overcategoryAmbientCone (SSet.const v_e) R_slice = R := by
    rw [overcategoryAmbientCone_eq]
    change (LeanFormalizations.Quasicategories.simplicialJoinAssociator _ _ _).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const v_e) _ R_slice).1 = R
    dsimp only [R_slice]
    rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hlim_Rslice : IsLimitDiagram R_slice :=
    (isLimitDiagram_overcategory_iff (SSet.const v_e) R_slice).2 (hR_amb.symm ▸ hlimR)
  let R_fixed := R_slice ≫ F_e
  have hlim_Rfixed : IsLimitDiagram R_fixed :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const v_e)) R_slice).2
      hlim_Rslice
  -- Identify `simplicialJoinInr _ _ ≫ R_slice = SSet.const w_s` and `F_e w_s = v_s`.
  let sSwap : (Δ[1] : SSet.{u + 1}) ⟶ Arr :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr)
  have hsSwap_tgt : stdSimplex.δ (0 : Fin 2) ≫ sSwap = SSet.const v_e := by
    have h1 := congrArg ((SSet.const (positive_sphereRightConeVertex m) :
        (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone m) ≫ ·)
      (show positive_arrowEdgeRightDiagram m sArr = positive_sphereRightConeProj m ≫ sSwap from rfl)
    rw [← Category.assoc, positive_sphereRightCone_const_vertex_comp_proj] at h1
    rw [← h1, SSet.const_comp, positive_arrowEdgeRightDiagram_vertex hs_tgt]
  have hws_join : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso 0 0).hom ≫ sSwap = SSet.const v_e := by
    rw [← Category.assoc, simplicialJoinInr_zero_zero_comp_stdIso, hsSwap_tgt]
  let w_s : (BandedGerbeEMAdapter.arrowSlice e) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (SSet.const v_e)).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ sSwap, hws_join⟩
  have hRslice_base : simplicialJoinInr _ _ ≫ R_slice = SSet.const w_s := by
    apply (simplicialOvercategoryHomEquiv (SSet.const v_e) _).injective
    apply Subtype.ext
    change overcategoryJoinDiagram (SSet.const v_e) (simplicialJoinInr _ _ ≫ R_slice) =
      overcategoryJoinDiagram (SSet.const v_e) (SSet.const w_s)
    rw [← simplicialJoinInr_overcategoryAmbientCone, hR_amb, hR, positive_overcategoryJoinDiagram_const_eq]
    dsimp only [positive_arrowEdgeRightDiagram]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv sSwap = SSet.yonedaEquiv (overVertexEdge v_e w_s)
    dsimp only [overVertexEdge, w_s]
    rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hFe_ws : F_e.app (op ⦋0⦌) w_s = v_s := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hv_s_fst]
      apply congrArg SSet.yonedaEquiv.symm
      apply (arrowVertexEquiv Arr).injective
      apply SSet.yonedaEquiv.injective
      rw [arrowVertexEquiv_functionSpaceVertexEquiv]
      change (arrowVertexEdge ((overcategoryArrow (SSet.const v_e)).app (op ⦋0⦌) w_s)).edge =
        SSet.yonedaEquiv sSwap
      rw [arrowVertexEdge_overcategoryArrow]
      change SSet.yonedaEquiv (overVertexEdge v_e w_s) = SSet.yonedaEquiv sSwap
      dsimp only [overVertexEdge, w_s]
      rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRfixed_base : simplicialJoinInr _ _ ≫ R_fixed = SSet.const v_s := by
    dsimp only [R_fixed]
    rw [← Category.assoc, hRslice_base, SSet.const_comp, hFe_ws]
  -- Obtain a cone morphism `κ : c ⟶ R_fixed` in `(FixedArrow e)_{/const v_s}` from terminality of `R_fixed`.
  have : (simplicialOvercategory (SSet.const v_s : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ FixedArrow e)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have tFixed := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim_Rfixed hRfixed_base))).isTerminal_homotopyCategory.some
  obtain ⟨κ, hκ⟩ := exists_edge_of_homMk_target (tFixed.from (HomotopyCategory.mk (coneSliceVertex c hc_base)))
  let σ : Edge (limitConeApex c) (limitConeApex R_fixed) :=
    (κ.map (simplicialOvercategoryProjection (SSet.const v_s))).ofEq
      (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex c hc_base)
      (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_fixed hRfixed_base)
  have hNat := fixedArrowEdge_naturality e σ
  -- Step 1: Identify `fixedArrowEdge e (limitConeApex R_fixed)` with `positive_rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁`.
  let restArr : simplicialOvercategory (positive_arrowEdgeRightDiagram m sArr) ⟶
      BandedGerbeEMAdapter.arrowSlice e :=
    simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m))
      (by rw [SSet.const_comp, positive_arrowEdgeRightDiagram_vertex hs_tgt])
  have hApexRslice : limitConeApex R_slice = restArr.app (op ⦋0⦌) (coneSliceVertex R hR) := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const v_e)).injective
    apply Subtype.ext
    dsimp only [limitConeApex, restArr]
    rw [simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    change overcategoryJoinDiagram (SSet.const v_e) (simplicialJoinInl _ _ ≫ R_slice) = _
    rw [overcategoryJoinDiagram_comp, positive_const_sphereRightConeVertex]
    dsimp only [overcategoryJoinDiagram, R_slice]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    congr 1
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinAssociator
      (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h1 := (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator
      (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
    exact (Iso.eq_comp_inv _).2 h1
  have hApexRfixed : limitConeApex R_fixed = F_e.app (op ⦋0⦌) (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) := by
    dsimp only [R_fixed, limitConeApex]
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← hApexRslice]
  have hEdgeR : (fixedArrowEdge e (limitConeApex R_fixed)).edge =
      (positive_rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁).edge := by
    rw [← positive_rightConeOverEdgeOfCone_edge_eq hs_tgt hd₀ hd₁ hR]
    change SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge (limitConeApex R_fixed) ≫
        fixedArrowToArrowsOver e) =
      SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) ≫
        BandedGerbeEMAdapter.arrowSliceNatural e)
    rw [hApexRfixed, ← overcategoryToFixedTargetArrowFiber_comp_fixedArrowToArrowsOver e,
      ← Category.assoc]
    apply congrArg (fun u ↦ SSet.yonedaEquiv (u ≫ fixedArrowToArrowsOver e))
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, tensorHom_fst,
        lift_fst_assoc, lift_fst, SSet.const_comp]; rfl
    · change IntervalCorrespondence.intervalEdge _ ≫ snd _ _ =
        IntervalCorrespondence.intervalEdge _ ≫ (F_e ⊗ₘ 𝟙 Δ[1]) ≫ snd _ _
      rw [tensorHom_snd, Category.comp_id]
      simp only [IntervalCorrespondence.intervalEdge, lift_snd]
  have hSideSource (i : Fin 2) {Z : X _⦋0⦌}
      (hEv : (arrowEndpoint X i).app (op ⦋0⦌) v_e = Z)
      {qZ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
      (hcZ : c ≫ fixedArrowEndpoint e i hEv = qZ ≫ overcategoryToFixedTargetArrowFiber (SSet.const Z)) :
      (fixedArrowEndpoint e i hEv).app (op ⦋0⦌) (limitConeApex c) =
        (overcategoryToFixedTargetArrowFiber (SSet.const Z)).app (op ⦋0⦌) (limitConeApex qZ) := by
    have h1 := congrArg (fun u ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ u)) hcZ
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
    exact h1
  have hSideTarget (i : Fin 2) {Z : X _⦋0⦌}
      (hdZ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
      (hEv : (arrowEndpoint X i).app (op ⦋0⦌) v_e = Z) :
      (fixedArrowEndpoint e i hEv).app (op ⦋0⦌) (limitConeApex R_fixed) =
        (overcategoryToFixedTargetArrowFiber (SSet.const Z)).app (op ⦋0⦌)
          (positive_rightConeSliceVertex hdZ
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])) := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint e i hEv) (op ⦋0⦌))
      (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))
    rw [hApexRfixed]
    exact h1.trans (congrArg ((overcategoryToFixedTargetArrowFiber (SSet.const Z)).app (op ⦋0⦌))
      (positive_rightConeOverEdgeOfCone_side_vertex hs_tgt i hdZ hEv hR))
  -- Step 2: Identify the two side edges of `hNat` with `positive_rightConeSliceIso`s.
  have hSide (i : Fin 2) {Z : X _⦋0⦌}
      (hdZ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
      (hEv : (arrowEndpoint X i).app (op ⦋0⦌) v_e = Z)
      {vZ : (sliceAt X Z) _⦋0⦌}
      {qZ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
      (hqZ : simplicialJoinInr _ _ ≫ qZ = SSet.const vZ)
      (hlimqZ : IsLimitDiagram qZ)
      (hlimRZ : IsLimitDiagram (R ≫ arrowEndpoint X i))
      (hEndZ : positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i =
        overcategoryJoinDiagram (SSet.const Z) (SSet.const vZ))
      (hcZ : c ≫ fixedArrowEndpoint e i hEv = qZ ≫ overcategoryToFixedTargetArrowFiber (SSet.const Z))
      (hrZ_qZ : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) qZ =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i)
      (hvZ_eq : positive_rightConeSliceVertex hdZ hrZ_qZ = limitConeApex qZ) :
      let FZ := overcategoryToFixedTargetArrowFiber (SSet.const Z)
      let : (fixedTargetArrowFiber (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_fixedTargetArrowFiber _
      have hsrc := hSideSource i hEv hcZ
      have htgt := hSideTarget i hdZ hEv
      homMk ((σ.map (fixedArrowEndpoint e i hEv)).ofEq hsrc htgt) =
        homotopyCategoryMap FZ
          (eqToHom (congrArg HomotopyCategory.mk hvZ_eq.symm) ≫
            (positive_rightConeSliceIso hdZ hrZ_qZ
              ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
              (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])
              hlimRZ).hom) := by
    intro FZ _ hsrc htgt
    let GZ : BandedGerbeEMAdapter.arrowSlice e ⟶ sliceAt X Z :=
      pointSliceMap (arrowEndpoint X i) v_e ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hEv)).hom
    let R_Z : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z :=
      R_slice ≫ GZ
    have hRZ_amb : overcategoryAmbientCone (SSet.const Z) R_Z = R ≫ arrowEndpoint X i := by
      have hEq : ∀ {a b : X _⦋0⦌} (hab : a = b) (T : SSet.{u + 1}) (k : T ⟶ sliceAt X a),
          (simplicialOvercategoryHomEquiv (SSet.const b) T
            (k ≫ (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
              hab)).hom)).val =
          (simplicialOvercategoryHomEquiv (SSet.const a) T k).val := by
        intro a b hab T k; subst hab; simp
      rw [overcategoryAmbientCone_eq]
      dsimp only [overcategoryJoinDiagram, R_Z, GZ]
      rw [← Category.assoc, hEq hEv, pointSliceMap, simplicialOvercategoryHomEquiv_change,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc]
      change overcategoryAmbientCone (SSet.const v_e) R_slice ≫ arrowEndpoint X i = _
      rw [hR_amb]
    have hRZ_base : simplicialJoinInr _ _ ≫ R_Z = SSet.const vZ := by
      apply (simplicialOvercategoryHomEquiv (SSet.const Z) _).injective
      apply Subtype.ext
      change overcategoryJoinDiagram (SSet.const Z) (simplicialJoinInr _ _ ≫ R_Z) =
        overcategoryJoinDiagram (SSet.const Z) (SSet.const vZ)
      rw [← simplicialJoinInr_overcategoryAmbientCone, hRZ_amb, ← Category.assoc, hR, hEndZ]
    have hlim_RZ : IsLimitDiagram R_Z :=
      (isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).2 (hRZ_amb.symm ▸ hlimRZ)
    have hRZ_FZ : R_fixed ≫ fixedArrowEndpoint e i hEv = R_Z ≫ FZ := by
      dsimp only [R_fixed, R_Z, GZ, FZ, F_e]
      rw [Category.assoc, overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint e i hEv,
        ← Category.assoc]
    have hvZ_fixed : (fixedArrowEndpoint e i hEv).app (op ⦋0⦌) v_s = FZ.app (op ⦋0⦌) vZ := by
      have h1 := congrArg (fun u ↦ (u.app (op ⦋0⦌)) (boundaryLastVertex (m + 1)))
        (show SSet.const v_s ≫ fixedArrowEndpoint e i hEv = SSet.const vZ ≫ FZ by
          rw [← hc_base, Category.assoc, hcZ, ← Category.assoc, hqZ])
      simpa [const_app_zero] using h1
    let chEnd : simplicialOvercategory (SSet.const v_s : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ FixedArrow e) ⟶
        simplicialOvercategory (SSet.const (FZ.app (op ⦋0⦌) vZ) :
          (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ fixedTargetArrowFiber (SSet.const Z)) :=
      simplicialOvercategoryChange (SSet.const v_s) (𝟙 _) (fixedArrowEndpoint e i hEv)
        (by rw [Category.id_comp, SSet.const_comp, hvZ_fixed])
    let chFZ : simplicialOvercategory (SSet.const vZ : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z) ⟶
        simplicialOvercategory (SSet.const (FZ.app (op ⦋0⦌) vZ) :
          (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ fixedTargetArrowFiber (SSet.const Z)) :=
      simplicialOvercategoryChange (SSet.const vZ) (𝟙 _) FZ
        (by rw [Category.id_comp, SSet.const_comp])
    have : (simplicialOvercategory (SSet.const vZ : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have : (simplicialOvercategory (SSet.const (FZ.app (op ⦋0⦌) vZ) :
        (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ fixedTargetArrowFiber (SSet.const Z))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hlim_RZFZ : IsLimitDiagram (R_Z ≫ FZ) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const Z)) R_Z).2 hlim_RZ
    have hRZFZ_base : simplicialJoinInr _ _ ≫ (R_Z ≫ FZ) = SSet.const (FZ.app (op ⦋0⦌) vZ) := by
      rw [← Category.assoc, hRZ_base, SSet.const_comp]
    have hqZFZ_base : simplicialJoinInr _ _ ≫ (qZ ≫ FZ) = SSet.const (FZ.app (op ⦋0⦌) vZ) := by
      rw [← Category.assoc, hqZ, SSet.const_comp]
    have hChEndV (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ FixedArrow e)
        (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const v_s)
        (q'' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
          fixedTargetArrowFiber (SSet.const Z))
        (hq'' : simplicialJoinInr _ _ ≫ q'' = SSet.const (FZ.app (op ⦋0⦌) vZ))
        (heq : q' ≫ fixedArrowEndpoint e i hEv = q'') :
        chEnd.app (op ⦋0⦌) (coneSliceVertex q' hq') = coneSliceVertex q'' hq'' := by
      apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
      dsimp only [chEnd]
      rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply, heq]
    have hChFZV (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
        (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const vZ) :
        chFZ.app (op ⦋0⦌) (coneSliceVertex q' hq') =
          coneSliceVertex (q' ≫ FZ) (by rw [← Category.assoc, hq', SSet.const_comp]) := by
      apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
      dsimp only [chFZ]
      rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    obtain ⟨emZ, hemZ⟩ := exists_edge_of_homMk_target (limitConeIso hqZ hlimqZ hRZ_base hlim_RZ).hom
    have tZ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2
        (isFinal_coneSliceVertex hlim_RZFZ hRZFZ_base))).isTerminal_homotopyCategory.some
    have hConeEq :
        homMk ((κ.map chEnd).ofEq (hChEndV c hc_base (qZ ≫ FZ) hqZFZ_base hcZ)
          (hChEndV R_fixed hRfixed_base (R_Z ≫ FZ) hRZFZ_base hRZ_FZ)) =
        homMk ((emZ.map chFZ).ofEq (hChFZV qZ hqZ) (hChFZV R_Z hRZ_base)) :=
      tZ.hom_ext _ _
    -- Project `hConeEq` to `fixedTargetArrowFiber (SSet.const Z)`.
    have hProj1 : chEnd ≫ simplicialOvercategoryProjection _ =
        simplicialOvercategoryProjection _ ≫ fixedArrowEndpoint e i hEv := by
      dsimp only [chEnd]
      exact simplicialOvercategoryChange_projection _ _ _ _
    have hProj2 : chFZ ≫ simplicialOvercategoryProjection _ =
        simplicialOvercategoryProjection _ ≫ FZ := by
      dsimp only [chFZ]
      exact simplicialOvercategoryChange_projection _ _ _ _
    have hRZ_v : limitConeApex R_Z = positive_rightConeSliceVertex hdZ
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR]) :=
      (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) R_Z hRZ_base).symm.trans
        (positive_rightConeSliceVertex_eq hEndZ.symm _ hdZ _ _ hRZ_amb)
    have hApexEq : homMk ((σ.map (fixedArrowEndpoint e i hEv)).ofEq hsrc htgt) =
        homotopyCategoryMap FZ ((limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom ≫
          eqToHom (congrArg HomotopyCategory.mk hRZ_v)) := by
      have hP := congrArg (homotopyCategoryMap (simplicialOvercategoryProjection _)) hConeEq
      have hTgtEq : (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneSliceVertex (R_Z ≫ FZ) hRZFZ_base) =
          FZ.app (op ⦋0⦌) (positive_rightConeSliceVertex hdZ
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])) := by
        rw [BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex, ← hRZ_v]
        dsimp only [limitConeApex]; rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hSrcEq : (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneSliceVertex (qZ ≫ FZ) hqZFZ_base) =
          FZ.app (op ⦋0⦌) (limitConeApex qZ) := by
        rw [BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex]
        dsimp only [limitConeApex]; rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hLHS : homotopyCategoryMap (simplicialOvercategoryProjection _)
          (homMk ((κ.map chEnd).ofEq (hChEndV c hc_base (qZ ≫ FZ) hqZFZ_base hcZ)
            (hChEndV R_fixed hRfixed_base (R_Z ≫ FZ) hRZFZ_base hRZ_FZ))) =
          eqToHom (congrArg HomotopyCategory.mk hSrcEq) ≫
          homMk ((σ.map (fixedArrowEndpoint e i hEv)).ofEq hsrc htgt) ≫
          eqToHom (congrArg HomotopyCategory.mk hTgtEq.symm) := by
        rw [homotopyCategoryMap_homMk]
        have hEdge : (((κ.map chEnd).ofEq (hChEndV c hc_base (qZ ≫ FZ) hqZFZ_base hcZ)
            (hChEndV R_fixed hRfixed_base (R_Z ≫ FZ) hRZFZ_base hRZ_FZ)).map
            (simplicialOvercategoryProjection _)).edge =
            ((σ.map (fixedArrowEndpoint e i hEv)).ofEq hsrc htgt).edge := by
          change ((chEnd ≫ simplicialOvercategoryProjection _).app (op ⦋1⦌)) κ.edge =
            ((simplicialOvercategoryProjection _ ≫ fixedArrowEndpoint e i hEv).app (op ⦋1⦌)) κ.edge
          rw [hProj1]
        have hEqKey : ∀ {a₁ a₂ b₁ b₂ : (fixedTargetArrowFiber (SSet.const Z)) _⦋0⦌}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (f₁ : Edge a₁ b₁) (f₂ : Edge a₂ b₂),
            f₁.edge = f₂.edge →
            homMk f₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk f₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf; subst ha hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hf]
        exact hEqKey hSrcEq hTgtEq _ _ hEdge
      have hRHS : homotopyCategoryMap (simplicialOvercategoryProjection _)
          (homMk ((emZ.map chFZ).ofEq (hChFZV qZ hqZ) (hChFZV R_Z hRZ_base))) =
          eqToHom (congrArg HomotopyCategory.mk hSrcEq) ≫
          homotopyCategoryMap FZ ((limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom ≫
            eqToHom (congrArg HomotopyCategory.mk hRZ_v)) ≫
          eqToHom (congrArg HomotopyCategory.mk hTgtEq.symm) := by
        rw [homotopyCategoryMap_homMk, homotopyCategoryMap_comp]
        have hApexEm : (limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom =
            homMk ((emZ.map (simplicialOvercategoryProjection _)).ofEq
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex qZ hqZ)
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_Z hRZ_base)) := by
          dsimp only [BandedGerbeCompatibility.limitConeApexIso,
            BandedGerbeCompatibility.homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
          rw [← hemZ, homotopyCategoryMap_homMk, homMk_ofEq_aux]
        rw [hApexEm, homotopyCategoryMap_homMk]
        have hEdge : (((emZ.map chFZ).ofEq (hChFZV qZ hqZ) (hChFZV R_Z hRZ_base)).map
            (simplicialOvercategoryProjection _)).edge =
            (((emZ.map (simplicialOvercategoryProjection _)).ofEq
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex qZ hqZ)
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_Z hRZ_base)).map FZ).edge := by
          change ((chFZ ≫ simplicialOvercategoryProjection _).app (op ⦋1⦌)) emZ.edge =
            ((simplicialOvercategoryProjection _ ≫ FZ).app (op ⦋1⦌)) emZ.edge
          rw [hProj2]
        have hEqKey : ∀ {a₁ a₂ b₁ b₂ : (fixedTargetArrowFiber (SSet.const Z)) _⦋0⦌}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (f₁ : Edge a₁ b₁) (f₂ : Edge a₂ b₂),
            f₁.edge = f₂.edge →
            homMk f₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk f₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf; subst ha hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hf]
        have h1 := hEqKey
          (show (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneSliceVertex (qZ ≫ FZ) hqZFZ_base) =
            FZ.app (op ⦋0⦌) (limitConeApex qZ) by
            rw [BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex]
            dsimp only [limitConeApex]; rw [← Category.assoc, SSet.yonedaEquiv_comp])
          (show (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneSliceVertex (R_Z ≫ FZ) hRZFZ_base) =
            FZ.app (op ⦋0⦌) (limitConeApex R_Z) by
            rw [BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex]
            dsimp only [limitConeApex]; rw [← Category.assoc, SSet.yonedaEquiv_comp])
          _ _ hEdge
        rw [h1]
        have hMapEq : ∀ {a b : (sliceAt X Z) _⦋0⦌} (h : a = b),
            homotopyCategoryMap FZ (eqToHom (congrArg HomotopyCategory.mk h)) =
              eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (FZ.app (op ⦋0⦌) v)) h) := by
          intro a b h; subst h; exact homotopyCategoryMap_id_law FZ a
        rw [hMapEq hRZ_v]
        simp only [Category.assoc, eqToHom_trans]
      rw [hLHS, hRHS] at hP
      have hCancelL := (cancel_epi (eqToHom _)).1 hP
      exact (cancel_mono (eqToHom _)).1 hCancelL
    rw [hApexEq]
    congr 1
    -- Finally identify `(limitConeApexIso qZ R_Z).hom ≫ eqToHom _` with `eqToHom hvZ_eq.symm ≫ positive_rightConeSliceIso`.
    have hAmbIso :
        (limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom ≫
          eqToHom (congrArg HomotopyCategory.mk
            ((positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) R_Z hRZ_base).symm.trans
              (positive_rightConeSliceVertex_eq hEndZ.symm _ hdZ _ _ hRZ_amb))) =
        eqToHom (congrArg HomotopyCategory.mk hvZ_eq.symm) ≫
          (positive_rightConeSliceIso hdZ hrZ_qZ
            ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])
            hlimRZ).hom := by
      let I := (iteratedOvercategoryJoinIso (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)
        (SSet.const vZ : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)).hom
      let dAmb := overcategoryJoinDiagram (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)
        (SSet.const vZ : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
      have : (simplicialOvercategory dAmb).Quasicategory := quasicategory_simplicialOvercategory _
      have hdAmb : dAmb.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z := by
        dsimp only [dAmb]; rw [← hEndZ]; exact hdZ
      let restZ : simplicialOvercategory dAmb ⟶ sliceAt X Z :=
        simplicialOvercategoryRestrict (SSet.const (positive_sphereRightConeVertex m))
          (by rw [SSet.const_comp, hdAmb])
      have hI_rest : I ≫ restZ = simplicialOvercategoryProjection (SSet.const vZ) := by
        have hRest (a : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone.{u} m)
            (ha : a ≫ dAmb = SSet.const Z)
            (h : a = simplicialJoinInr _ _) :
            simplicialOvercategoryRestrict a ha =
              simplicialOvercategoryRestrict (simplicialJoinInr _ _)
                (simplicialJoinInr_overcategoryJoinDiagram (SSet.const Z) (SSet.const vZ)) := by
          subst a
          rfl
        dsimp only [restZ, I]
        rw [hRest _ _ (positive_const_sphereRightConeVertex m)]
        exact iteratedOvercategoryJoinIso_comp_restrictInr (SSet.const Z) (SSet.const vZ)
      have hIV (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
          (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const vZ) :
          I.app (op ⦋0⦌) (coneSliceVertex q' hq') =
            coneSliceVertex (overcategoryAmbientCone (SSet.const Z) q')
              (by rw [simplicialJoinInr_overcategoryAmbientCone, hq']) :=
        iteratedOvercategoryJoinIso_app_coneSliceVertex (SSet.const Z) q' hq'
      have hTermAmb :
          homMk ((emZ.map I).ofEq (hIV qZ hqZ) (hIV R_Z hRZ_base)) =
          (limitConeIso (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) qZ = dAmb by
              rw [simplicialJoinInr_overcategoryAmbientCone, hqZ])
            ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
            (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) R_Z = dAmb by
              rw [simplicialJoinInr_overcategoryAmbientCone, hRZ_base])
            ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ)).hom := by
        have tA := ((isTruncatedObject_neg_two_iff_isHFinal _).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2
            (isFinal_coneSliceVertex ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ)
              (by rw [simplicialJoinInr_overcategoryAmbientCone, hRZ_base])))).isTerminal_homotopyCategory.some
        exact tA.hom_ext _ _
      have hPush := congrArg (homotopyCategoryMap restZ) hTermAmb
      have hPushL : homotopyCategoryMap restZ (homMk ((emZ.map I).ofEq (hIV qZ hqZ) (hIV R_Z hRZ_base))) =
          eqToHom (congrArg HomotopyCategory.mk (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) qZ hqZ)) ≫
          (limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom ≫
          eqToHom (congrArg HomotopyCategory.mk (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) R_Z hRZ_base).symm) := by
        rw [homotopyCategoryMap_homMk]
        have hApexEm : (limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom =
            homMk ((emZ.map (simplicialOvercategoryProjection _)).ofEq
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex qZ hqZ)
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_Z hRZ_base)) := by
          dsimp only [BandedGerbeCompatibility.limitConeApexIso,
            BandedGerbeCompatibility.homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
          rw [← hemZ, homotopyCategoryMap_homMk, homMk_ofEq_aux]
        rw [hApexEm]
        have hEdge : (((emZ.map I).ofEq (hIV qZ hqZ) (hIV R_Z hRZ_base)).map restZ).edge =
            ((emZ.map (simplicialOvercategoryProjection _)).ofEq
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex qZ hqZ)
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_Z hRZ_base)).edge := by
          change ((I ≫ restZ).app (op ⦋1⦌)) emZ.edge =
            ((simplicialOvercategoryProjection _).app (op ⦋1⦌)) emZ.edge
          rw [hI_rest]
        have hEqKey : ∀ {a₁ a₂ b₁ b₂ : (sliceAt X Z) _⦋0⦌}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (f₁ : Edge a₁ b₁) (f₂ : Edge a₂ b₂),
            f₁.edge = f₂.edge →
            homMk f₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk f₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf; subst ha hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hf]
        exact hEqKey (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) qZ hqZ)
          (positive_rightConeSliceVertex_overcategoryAmbientCone (m := m) R_Z hRZ_base) _ _ hEdge
      have hPushR : homotopyCategoryMap restZ
          (limitConeIso (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) qZ = dAmb by
              rw [simplicialJoinInr_overcategoryAmbientCone, hqZ])
            ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
            (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) R_Z = dAmb by
              rw [simplicialJoinInr_overcategoryAmbientCone, hRZ_base])
            ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ)).hom =
          (positive_rightConeSliceIso hdAmb _ ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
            _ ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ)).hom := rfl
      have hTrans : ∀ {d₁ d₂ : positive_sphereRightCone.{u} m ⟶ X} (hdEq : d₁ = d₂)
          (hZ₁ : d₁.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
          (hZ₂ : d₂.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
          {rA rB₁ rB₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
          (hrA₁ : simplicialJoinInr _ _ ≫ rA = d₁) (hrA₂ : simplicialJoinInr _ _ ≫ rA = d₂)
          (hlA : IsLimitDiagram rA)
          (hrB₁ : simplicialJoinInr _ _ ≫ rB₁ = d₁) (hrB₂ : simplicialJoinInr _ _ ≫ rB₂ = d₂)
          (hlB₁ : IsLimitDiagram rB₁) (hlB₂ : IsLimitDiagram rB₂) (hB : rB₁ = rB₂),
          eqToHom (congrArg HomotopyCategory.mk (positive_rightConeSliceVertex_eq hdEq.symm hZ₂ hZ₁ hrA₂ hrA₁ rfl)) ≫
            (positive_rightConeSliceIso hZ₁ hrA₁ hlA hrB₁ hlB₁).hom ≫
            eqToHom (congrArg HomotopyCategory.mk (positive_rightConeSliceVertex_eq hdEq hZ₁ hZ₂ hrB₁ hrB₂ hB)) =
          (positive_rightConeSliceIso hZ₂ hrA₂ hlA hrB₂ hlB₂).hom := by
        intro d₁ d₂ hdEq hZ₁ hZ₂ rA rB₁ rB₂ hrA₁ hrA₂ hlA hrB₁ hrB₂ hlB₁ hlB₂ hB
        subst hdEq hB; simp
      rw [hPushL, hPushR] at hPush
      have h2 := hTrans hEndZ.symm hdAmb hdZ
        (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) qZ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hqZ])
        hrZ_qZ ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
        (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) R_Z = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hRZ_base])
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ) hlimRZ hRZ_amb
      rw [← h2, ← hPush]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hAmbIso]
  -- Combine Step 1 and Step 2 inside `hNat`!
  have hS0 := congrArg (homotopyCategoryMap (fixedTargetOfSource e))
    (hSide 0 hd₀ (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)
      hq₀ hlimq₀ hlimR₀ hEnd₀ hc₀ hr0_q0 hv0_eq)
  have hS1 := congrArg (homotopyCategoryMap (fixedTargetOfTarget e))
    (hSide 1 hd₁ (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)
      hq₁ hlimq₁ hlimR₁ hEnd₁ hc₁ hr1_q1 hv1_eq)
  have hComp0 : homotopyCategoryMap (fixedTargetOfSource e)
      (homotopyCategoryMap F_S (eqToHom (congrArg HomotopyCategory.mk hv0_eq.symm) ≫
        (positive_rightConeSliceIso hd₀ hr0_q0 ((isLimitDiagram_overcategory_iff (SSet.const S) q₀).1 hlimq₀)
          (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])
          hlimR₀).hom)) =
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) _)) ≫
      homotopyCategoryMap (ArrowsOver.ofSource e)
        (eqToHom (congrArg HomotopyCategory.mk hv0_eq.symm) ≫
          (positive_rightConeSliceIso hd₀ hr0_q0 ((isLimitDiagram_overcategory_iff (SSet.const S) q₀).1 hlimq₀)
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])
            hlimR₀).hom) ≫
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) _).symm) := by
    rw [← homotopyCategoryMap_comp_eq_law (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  have hComp1 : homotopyCategoryMap (fixedTargetOfTarget e)
      (homotopyCategoryMap F_Y (eqToHom (congrArg HomotopyCategory.mk hv1_eq.symm) ≫
        (positive_rightConeSliceIso hd₁ hr1_q1 ((isLimitDiagram_overcategory_iff (SSet.const Y) q₁).1 hlimq₁)
          (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])
          hlimR₁).hom)) =
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) _)) ≫
      homotopyCategoryMap (ArrowsOver.ofTarget e)
        (eqToHom (congrArg HomotopyCategory.mk hv1_eq.symm) ≫
          (positive_rightConeSliceIso hd₁ hr1_q1 ((isLimitDiagram_overcategory_iff (SSet.const Y) q₁).1 hlimq₁)
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])
            hlimR₁).hom) ≫
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) _).symm) := by
    rw [← homotopyCategoryMap_comp_eq_law (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  rw [hComp0, homotopyCategoryMap_homMk] at hS0
  rw [hComp1, homotopyCategoryMap_homMk] at hS1
  have hFinal : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : (ArrowsOver e) _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      (f₁ : Edge a₁ c₁) (f₂ : Edge a₂ c₂) (hf : f₁.edge = f₂.edge)
      (g₁ : Edge b₁ d₁) (g₂ : Edge b₂ d₂) (hg : g₁.edge = g₂.edge)
      (p : Edge a₁ b₁) (q : Edge c₁ d₁)
      (hsq : homMk f₁ ≫ homMk q = homMk p ≫ homMk g₁)
      {p' : HomotopyCategory.mk a₂ ⟶ HomotopyCategory.mk b₂}
      {q' : HomotopyCategory.mk c₂ ⟶ HomotopyCategory.mk d₂}
      (hp : homMk (p.ofEq ha hb) = p') (hq : homMk (q.ofEq hc hd) = q'),
      homMk f₂ ≫ q' = p' ≫ homMk g₂ := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ha hb hc hd f₁ f₂ hf g₁ g₂ hg p q hsq p' q' hp hq
    subst ha hb hc hd
    rw [← hp, ← hq, ← Edge.ext hf, ← Edge.ext hg]
    exact hsq
  have h0b : (fixedTargetOfSource e).app (op ⦋0⦌)
      ((fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)).app (op ⦋0⦌)
        (limitConeApex R_fixed)) =
      (ArrowsOver.ofSource e).app (op ⦋0⦌) (positive_rightConeSliceVertex hd₀
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])) := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint e 0
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)) (op ⦋0⦌))
      (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))
    rw [hApexRfixed]
    change (fixedTargetOfSource e).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const v_e) ≫
        fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)).app (op ⦋0⦌)
        (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))) = _
    rw [h1]
    change (fixedTargetOfSource e).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌)
        ((pointSliceMap (arrowEndpoint X 0) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
          (eqToIso _).hom).app (op ⦋0⦌) (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)))) = _
    dsimp only [restArr]
    rw [positive_rightConeOverEdgeOfCone_side_vertex hs_tgt 0 hd₀
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e) hR]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) _
  have h1b : (fixedTargetOfTarget e).app (op ⦋0⦌)
      ((fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)).app (op ⦋0⦌)
        (limitConeApex R_fixed)) =
      (ArrowsOver.ofTarget e).app (op ⦋0⦌) (positive_rightConeSliceVertex hd₁
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])) := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint e 1
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)) (op ⦋0⦌))
      (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))
    rw [hApexRfixed]
    change (fixedTargetOfTarget e).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const v_e) ≫
        fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)).app (op ⦋0⦌)
        (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))) = _
    rw [h1]
    change (fixedTargetOfTarget e).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const Y)).app (op ⦋0⦌)
        ((pointSliceMap (arrowEndpoint X 1) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
          (eqToIso _).hom).app (op ⦋0⦌) (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)))) = _
    dsimp only [restArr]
    rw [positive_rightConeOverEdgeOfCone_side_vertex hs_tgt 1 hd₁
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e) hR]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) _
  refine hFinal h0a h0b h1a h1b (fixedArrowEdge e (limitConeApex c))
    ((fixedArrowEdge e (limitConeApex c)).ofEq h0a h1a) rfl
    (fixedArrowEdge e (limitConeApex R_fixed))
    (positive_rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁) hEdgeR _ _ hNat ?_ ?_
  · let hEv := LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e
    have hRside : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by rw [← Category.assoc, hR]
    have hEq : (((σ.map (fixedArrowEndpoint e 0 hEv)).map (fixedTargetOfSource e)).ofEq h0a h0b) =
        (((σ.map (fixedArrowEndpoint e 0 hEv)).ofEq (hSideSource 0 hEv hc₀)
          (hSideTarget 0 hd₀ hEv)).map (fixedTargetOfSource e)).ofEq
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) (limitConeApex q₀))
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌))
            (positive_rightConeSliceVertex hd₀ hRside)) := by
      apply Edge.ext; rfl
    rw [hEq, homMk_ofEq_aux, hS0]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  · let hEv := LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e
    have hRside : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by rw [← Category.assoc, hR]
    have hEq : (((σ.map (fixedArrowEndpoint e 1 hEv)).map (fixedTargetOfTarget e)).ofEq h1a h1b) =
        (((σ.map (fixedArrowEndpoint e 1 hEv)).ofEq (hSideSource 1 hEv hc₁)
          (hSideTarget 1 hd₁ hEv)).map (fixedTargetOfTarget e)).ofEq
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) (limitConeApex q₁))
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌))
            (positive_rightConeSliceVertex hd₁ hRside)) := by
      apply Edge.ext; rfl
    rw [hEq, homMk_ofEq_aux, hS1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]

/-! #### Applications of `positive_rightConeOverEdge_of_fixedArrowCone` to `P.overEdge` and `Q_ι` -/


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem positive_fixedArrowEdge_id_apex_map
    {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {e : Edge S Y}
    (J : ArrowsOver (Edge.id S) ⟶ ArrowsOver e)
    (hArrow : J ≫ ArrowsOver.toArrow e = ArrowsOver.toArrow (Edge.id S))
    (hInterval : J ≫ ArrowsOver.toInterval e = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {m : ℕ} (Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)) :
    ((fixedArrowEdge (Edge.id S) (limitConeApex (Q ≫ arrowOfSliceToFixedId S))).map J).edge =
      ((sphereCotensorApexEdge Q).map (ArrowsOver.ofSource e)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (IntervalCorrespondence.intervalEdge (limitConeApex (Q ≫ arrowOfSliceToFixedId S)) ≫
      fixedArrowToArrowsOver (Edge.id S))) ≫ J = _
  rw [Equiv.symm_apply_apply]
  have hApexQ : limitConeApex (Q ≫ arrowOfSliceToFixedId S) =
      (arrowOfSliceToFixedId S).app (op ⦋0⦌) (limitConeApex Q) := by
    dsimp only [limitConeApex]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rw [hApexQ]
  apply pullback.hom_ext
  · rw [Category.assoc, hArrow]
    change _ = (SSet.yonedaEquiv.symm (sphereCotensorApexEdge Q).edge ≫ ArrowsOver.ofSource e) ≫
      ArrowsOver.toArrow e
    rw [Category.assoc (SSet.yonedaEquiv.symm _), ArrowsOver.ofSource_toArrow]
    have hInt : IntervalCorrespondence.intervalEdge ((arrowOfSliceToFixedId S).app (op ⦋0⦌) (limitConeApex Q)) ≫
        fixedArrowToArrowsOver (Edge.id S) =
        IntervalCorrespondence.intervalEdge (limitConeApex Q) ≫
          (arrowOfSliceToFixedId S ⊗ₘ 𝟙 Δ[1]) ≫ fixedArrowToArrowsOver (Edge.id S) := by
      rw [← Category.assoc]
      apply congrArg (· ≫ fixedArrowToArrowsOver (Edge.id S))
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [← Category.assoc, hInt, arrowOfSliceToFixedId_toArrowsOver, Category.assoc,
      pullback.lift_fst, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, ← Category.assoc]
    have hApexEdge : SSet.yonedaEquiv.symm (sphereCotensorApexEdge Q).edge =
        arrowVertexEquiv (sliceAt X S) (limitConeApex Q) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]; rfl
    rw [hApexEdge]
    change _ = ((Δ[1] : SSet.{u + 1}) ◁ (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.yonedaEquiv.symm (limitConeApex Q)))) ≫ uncurry (overcategoryArrow (SSet.const S))
    exact congrArg (· ≫ uncurry (overcategoryArrow (SSet.const S)))
      (whiskerLeft_intervalEdge_eval (limitConeApex Q))
  · rw [Category.assoc, hInterval, SSet.comp_const]
    change _ = (SSet.yonedaEquiv.symm (sphereCotensorApexEdge Q).edge ≫ ArrowsOver.ofSource e) ≫
      ArrowsOver.toInterval e
    rw [Category.assoc (SSet.yonedaEquiv.symm _), ArrowsOver.ofSource_toInterval, SSet.comp_const]


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem positive_rightConeOverEdgeOfCone_slice_face
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    {f g : (sliceAt X S) _⦋0⦌} (l : Edge f g)
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge l))
    (hQ₀ : IsLimitDiagram (Q ≫ arrowEndpoint _ 0))
    (hQ₁ : IsLimitDiagram (Q ≫ arrowEndpoint _ 1))
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hFace : sArr = SSet.yonedaEquiv.symm l.edge ≫ overcategoryArrow (SSet.const S))
    (ht : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm (Edge.id S).edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr)
    (hlimR : IsLimitDiagram R)
    (hlimR₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlimR₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1))
    (hd₀ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = S)
    (hd₁ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = S)
    (he₀ : positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const f))
    (he₁ : positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const g))
    (J : ArrowsOver (Edge.id S) ⟶ ArrowsOver e)
    (hJArrow : J ≫ ArrowsOver.toArrow e = ArrowsOver.toArrow (Edge.id S))
    (hJInterval : J ≫ ArrowsOver.toInterval e = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hSrc : ArrowsOver.ofSource (Edge.id S) ≫ J = ArrowsOver.ofSource e)
    (hTgt : ArrowsOver.ofTarget (Edge.id S) ≫ J = ArrowsOver.ofSource e) :
    have hr₀ : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by rw [← Category.assoc, hR]
    have hr₁ : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by rw [← Category.assoc, hR]
    let j₀ := positive_rightConeComparisonFromSlice (sphereCotensorArrowCone_base_zero hQ) hQ₀
      hd₀ he₀ hr₀ hlimR₀ rfl
    let j₁ := positive_rightConeComparisonFromSlice (sphereCotensorArrowCone_base_one hQ) hQ₁
      hd₁ he₁ hr₁ hlimR₁ rfl
    let k := eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hSrc (op ⦋0⦌)) (positive_rightConeSliceVertex hd₀ hr₀)).symm) ≫
      homotopyCategoryMap J (homMk (positive_rightConeOverEdgeOfCone ht hR hd₀ hd₁)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hTgt (op ⦋0⦌)) (positive_rightConeSliceVertex hd₁ hr₁)))
    homotopyCategoryMap (ArrowsOver.ofSource e) (homMk (sphereCotensorApexEdge Q)) ≫
        homotopyCategoryMap (ArrowsOver.ofSource e) j₁.hom =
      homotopyCategoryMap (ArrowsOver.ofSource e) j₀.hom ≫ k := by
  intro hr₀ hr₁ j₀ j₁ k
  have hApp := positive_rightConeOverEdge_of_fixedArrowCone ht hd₀ hd₁ hR hlimR hlimR₀ hlimR₁
    (sphereCotensorArrowCone_base_zero hQ) hQ₀
    (sphereCotensorArrowCone_base_one hQ) hQ₁ he₀ he₁ (Q ≫ arrowOfSliceToFixedId S)
    (v_s := (arrowOfSliceToFixedId S).app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge l))
    (by rw [← Category.assoc, hQ, SSet.const_comp])
    (by rw [hFace]; exact arrowOfSliceToFixedId_vertex l)
    (by rw [Category.assoc, arrowOfSliceToFixedId_endpoint, Category.assoc])
    (by rw [Category.assoc, arrowOfSliceToFixedId_endpoint, Category.assoc])
  have hEdge := positive_fixedArrowEdge_id_apex_map J hJArrow hJInterval Q
  let F := ArrowsOver.ofSource e
  have hPush := congrArg (homotopyCategoryMap J) hApp
  dsimp only at hPush
  simp only [homotopyCategoryMap_comp, homotopyCategoryMap_homMk] at hPush
  simp only [homotopyCategoryMap_comp_cast hSrc, homotopyCategoryMap_comp_cast hTgt] at hPush
  rw [homMk_map_ofEq_eq_of_edge_eq J
    (fixedArrowEdge (Edge.id S) (limitConeApex (Q ≫ arrowOfSliceToFixedId S)))
    ((sphereCotensorApexEdge Q).map F) hEdge] at hPush
  have hh := congrArg (fun u ↦ eqToHom (congrArg HomotopyCategory.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app hSrc (op ⦋0⦌))
      (limitConeApex (Q ≫ arrowEndpoint _ 0))).symm) ≫ u ≫
    eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app hTgt (op ⦋0⦌))
        (positive_rightConeSliceVertex hd₁ hr₁)))) hPush
  have hMapEq {C D : SSet.{u + 1}} (P : C ⟶ D) {v w : C _⦋0⦌}
      (h : HomotopyCategory.mk v = HomotopyCategory.mk w) :
      homotopyCategoryMap P (eqToHom h) =
        eqToHom (congrArg (SSet.mapHomotopyCategory P).obj h) :=
    eqToHom_map (SSet.mapHomotopyCategory P) h
  simpa only [j₀, j₁, positive_rightConeComparisonFromSlice, Iso.trans_hom, eqToIso.hom, k,
    hMapEq, homotopyCategoryMap_comp, homotopyCategoryMap_homMk, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using hh


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem positive_rightConeOverEdgeOfCone_pullback_face
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge))
    {g : (sliceAt X Y) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q)
    {a : (sliceAt X Y) _⦋0⦌} (ha : limitConeApex q = a)
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hFace : sArr = IntervalCorrespondence.intervalEdge g ≫ P.square)
    (ht : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr)
    (hlimR : IsLimitDiagram R)
    (hlimR₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlimR₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1))
    (hd₀ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = S)
    (hd₁ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = Y)
    (he₀ : positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const (P.functor.app (op ⦋0⦌) g)))
    (he₁ : positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const Y) (SSet.const g)) :
    have hqP : simplicialJoinInr _ _ ≫ (q ≫ P.functor) =
        SSet.const (P.functor.app (op ⦋0⦌) g) := by
      rw [← Category.assoc, hq, SSet.const_comp]
    have haP : limitConeApex (q ≫ P.functor) = P.functor.app (op ⦋0⦌) a := by
      dsimp only [limitConeApex]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact congrArg (P.functor.app (op ⦋0⦌) ·) ha
    have hr₀ : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by rw [← Category.assoc, hR]
    have hr₁ : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) =
        positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by rw [← Category.assoc, hR]
    let i₀ := positive_rightConeComparisonFromSlice hqP (P.isLimitDiagram_comp_functor hlim)
      hd₀ he₀ hr₀ hlimR₀ haP
    let i₁ := positive_rightConeComparisonFromSlice hq hlim hd₁ he₁ hr₁ hlimR₁ ha
    homMk (P.overEdge a) ≫ homotopyCategoryMap (ArrowsOver.ofTarget e) i₁.hom =
      homotopyCategoryMap (ArrowsOver.ofSource e) i₀.hom ≫
        homMk (positive_rightConeOverEdgeOfCone ht hR hd₀ hd₁) := by
  intro hqP haP hr₀ hr₁ i₀ i₁
  have hApp := positive_rightConeOverEdge_of_fixedArrowCone ht hd₀ hd₁ hR hlimR hlimR₀ hlimR₁
    hqP (P.isLimitDiagram_comp_functor hlim) hq hlim he₀ he₁ (q ≫ slicePullbackToFixedArrow P)
    (v_s := (slicePullbackToFixedArrow P).app (op ⦋0⦌) g)
    (by rw [← Category.assoc, hq, SSet.const_comp])
    (by rw [hFace]; exact slicePullbackToFixedArrow_vertex P g)
    (by rw [Category.assoc, slicePullbackToFixedArrow_endpoint_zero, Category.assoc])
    (by rw [Category.assoc, slicePullbackToFixedArrow_endpoint_one])
  have hEdge : (fixedArrowEdge e (limitConeApex (q ≫ slicePullbackToFixedArrow P))).edge =
      (P.overEdge a).edge := by
    have hApexP : limitConeApex (q ≫ slicePullbackToFixedArrow P) =
        (slicePullbackToFixedArrow P).app (op ⦋0⦌) a := by
      dsimp only [limitConeApex]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact congrArg ((slicePullbackToFixedArrow P).app (op ⦋0⦌) ·) ha
    rw [hApexP]
    exact fixedArrowEdge_slicePullbackToFixedArrow P a
  have hMapEq {C D : SSet.{u + 1}} (F : C ⟶ D) {v w : C _⦋0⦌}
      (h : HomotopyCategory.mk v = HomotopyCategory.mk w) :
      homotopyCategoryMap F (eqToHom h) =
        eqToHom (congrArg (SSet.mapHomotopyCategory F).obj h) :=
    eqToHom_map (SSet.mapHomotopyCategory F) h
  dsimp only at hApp
  rw [homMk_ofEq_aux, homMk_eq_of_edge_eq_with_casts _ (P.overEdge a) hEdge] at hApp
  have hh := congrArg (castVertex (ArrowsOver.ofSource e) haP.symm ≫ ·) hApp
  simpa only [castVertex, i₀, i₁, positive_rightConeComparisonFromSlice, Iso.trans_hom,
    eqToIso.hom, hMapEq, homotopyCategoryMap_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using hh


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem positive_projected_rightConeOverEdgeOfCone_comp
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    (α : Edge.CompStruct (Edge.id S) e e)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hσ : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm α.simplex)
    (p : ArrowsOverTriangle α ⟶ ArrowsOver e)
    (hp₀ : ArrowsOverTriangle.ofVertex₀ α ≫ p = ArrowsOver.ofSource e)
    (hp₁ : ArrowsOverTriangle.ofVertex₁ α ≫ p = ArrowsOver.ofSource e)
    (hp₂ : ArrowsOverTriangle.ofVertex₂ α ≫ p = ArrowsOver.ofTarget e)
    (hp₁₂ : ArrowsOverTriangle.ofEdge₁₂ α ≫ p = 𝟙 (ArrowsOver e))
    (hp₀₂ : ArrowsOverTriangle.ofEdge₀₂ α ≫ p = 𝟙 (ArrowsOver e))
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X)
    (hR : simplicialJoinInr _ _ ≫ R =
      positive_sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ))
    {b : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hb : stdSimplex.δ (1 : Fin 3) ≫ σ = b) :
    let d₂ := positive_arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ)
    let d₀ := positive_arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ)
    let d₁ := positive_arrowEdgeRightDiagram m b
    ∀ (ht₂ : (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm (Edge.id S).edge)
      (ht₀ : (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
      (ht₁ : b ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
      (hR₂ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 2) = d₂)
      (hR₀ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 0) = d₀)
      (hR₁ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 1) = d₁)
      (hd₂₀ : (d₂ ≫ arrowEndpoint X 0).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
      (hd₂₁ : (d₂ ≫ arrowEndpoint X 1).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
      (hd₀₀ : (d₀ ≫ arrowEndpoint X 0).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
      (hd₀₁ : (d₀ ≫ arrowEndpoint X 1).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Y)
      (hd₁₀ : (d₁ ≫ arrowEndpoint X 0).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
      (hd₁₁ : (d₁ ≫ arrowEndpoint X 1).app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Y),
    have getBoundary (k : Fin 3) {d : positive_sphereRightCone m ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
        (h : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X k) = d) (i : Fin 2) :
        simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X k) ≫ arrowEndpoint X i) = d ≫ arrowEndpoint X i := by
      rw [← Category.assoc, h]
    let x₀ := positive_rightConeSliceVertex hd₂₀ (getBoundary 2 hR₂ 0)
    let x₁ := positive_rightConeSliceVertex hd₂₁ (getBoundary 2 hR₂ 1)
    let x₁' := positive_rightConeSliceVertex hd₀₀ (getBoundary 0 hR₀ 0)
    let y₂ := positive_rightConeSliceVertex hd₀₁ (getBoundary 0 hR₀ 1)
    let x₀' := positive_rightConeSliceVertex hd₁₀ (getBoundary 1 hR₁ 0)
    let y₂' := positive_rightConeSliceVertex hd₁₁ (getBoundary 1 hR₁ 1)
    let F := ArrowsOver.ofSource e
    let G := ArrowsOver.ofTarget e
    let J := ArrowsOverTriangle.ofEdge₀₁ α ≫ p
    ∀ (hs₀ : ArrowsOver.ofSource (Edge.id S) ≫ J = F)
      (hs₁ : ArrowsOver.ofTarget (Edge.id S) ≫ J = F)
      (hv₀ : x₀ = x₀') (hv₁ : x₁ = x₁') (hv₂ : y₂ = y₂'),
    let u₂ := homMk (positive_rightConeOverEdgeOfCone ht₂ hR₂ hd₂₀ hd₂₁)
    let u₀ := homMk (positive_rightConeOverEdgeOfCone ht₀ hR₀ hd₀₀ hd₀₁)
    let u₁ := homMk (positive_rightConeOverEdgeOfCone ht₁ hR₁ hd₁₀ hd₁₁)
    let u₂' := castVertexOfMapEq hs₀.symm x₀ ≫ homotopyCategoryMap J u₂ ≫ castVertexOfMapEq hs₁ x₁
    u₂' ≫ castVertex F hv₁ ≫ u₀ = castVertex F hv₀ ≫ u₁ ≫ castVertex G hv₂.symm := by
  subst b
  intro d₂ d₀ d₁ ht₂ ht₀ ht₁ hR₂ hR₀ hR₁ hd₂₀ hd₂₁ hd₀₀ hd₀₁ hd₁₀ hd₁₁ getBoundary
    x₀ x₁ x₁' y₂ x₀' y₂' F G J hs₀ hs₁ hv₀ hv₁ hv₂ u₂ u₀ u₁ u₂'
  have hRaw : ArrowsOverTriangle.map₀₁ α u₂ ≫
      castVertex (ArrowsOverTriangle.ofVertex₁ α) hv₁ ≫ ArrowsOverTriangle.map₁₂ α u₀ =
      castVertex (ArrowsOverTriangle.ofVertex₀ α) hv₀ ≫
        ArrowsOverTriangle.map₀₂ α u₁ ≫ castVertex (ArrowsOverTriangle.ofVertex₂ α) hv₂.symm :=
    positive_rightConeOverEdgeOfCone_comp α σ hσ R hR hd₂₀ hd₂₁ hd₀₁
  exact projected_arrowTriangle_comp α p hp₀ hp₁ hp₂ hp₁₂ hp₀₂
    (x₀ := x₀) (x₁ := x₁) (x₁' := x₁') (x₀' := x₀') (y₂ := y₂) (y₂' := y₂')
    hv₀ hv₁ hv₂ u₂ u₀ u₁ hRaw


end

end HigherToposTheory.RelativeBandFunctor

end

section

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
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private theorem positive_rightConeComparisonFromSlice_match
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {Z : X _⦋0⦌}
    {v : (sliceAt X Z) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) (hl : IsLimitDiagram q)
    {d₀ d₁ : positive_sphereRightCone.{u} m ⟶ X}
    (hd₀ : d₀.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
    (hd₁ : d₁.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
    (he₀ : d₀ = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    (he₁ : d₁ = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    {r₀ r₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr₀ : simplicialJoinInr _ _ ≫ r₀ = d₀) (hl₀ : IsLimitDiagram r₀)
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d₁) (hl₁ : IsLimitDiagram r₁)
    (hr : r₀ = r₁) {a : (sliceAt X Z) _⦋0⦌} (ha : limitConeApex q = a) :
    let i₀ := positive_rightConeComparisonFromSlice hq hl hd₀ he₀ hr₀ hl₀ ha
    let i₁ := positive_rightConeComparisonFromSlice hq hl hd₁ he₁ hr₁ hl₁ ha
    let e := eqToHom (congrArg HomotopyCategory.mk
      (positive_rightConeSliceVertex_eq (he₀.trans he₁.symm) hd₀ hd₁ hr₀ hr₁ hr))
    i₀.hom ≫ e = i₁.hom ∧ i₀.inv ≫ i₁.hom = e ∧
      eqToHom (congrArg HomotopyCategory.mk
        (positive_rightConeSliceVertex_eq (he₀.trans he₁.symm) hd₀ hd₁ hr₀ hr₁ hr).symm) ≫ i₀.inv = i₁.inv := by
  subst d₀ d₁ r₁
  intro i₀ i₁ H
  have h : i₀ = i₁ := rfl
  change i₀.hom ≫ 𝟙 _ = i₁.hom ∧ i₀.inv ≫ i₁.hom = 𝟙 _ ∧ 𝟙 _ ≫ i₀.inv = i₁.inv
  rw [← h]
  exact ⟨Category.comp_id _, i₀.inv_hom_id, Category.id_comp _⟩

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem positive_limitConeApexIso_comp_rightConeComparisonFromSlice
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {Z : X _⦋0⦌}
    {v : (sliceAt X Z) _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const v) (hl₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const v) (hl₂ : IsLimitDiagram q₂)
    {d : positive_sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = Z)
    (he : d = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r = d) (hlr : IsLimitDiagram r)
    {a : (sliceAt X Z) _⦋0⦌} (ha : limitConeApex q₁ = a)
    {b : (sliceAt X Z) _⦋0⦌} (hb : limitConeApex q₂ = b) :
    eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
      (limitConeApexIso hq₁ hl₁ hq₂ hl₂).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hb) ≫
          (positive_rightConeComparisonFromSlice hq₂ hl₂ hd he hr hlr hb).hom =
      (positive_rightConeComparisonFromSlice hq₁ hl₁ hd he hr hlr ha).hom := by
  let r₁ := overcategoryAmbientCone (SSet.const Z) q₁
  let r₂ := overcategoryAmbientCone (SSet.const Z) q₂
  have hr₁ : simplicialJoinInr _ _ ≫ r₁ = d := by
    dsimp only [r₁]
    rw [he, simplicialJoinInr_overcategoryAmbientCone, hq₁]
  have hr₂ : simplicialJoinInr _ _ ≫ r₂ = d := by
    dsimp only [r₂]
    rw [he, simplicialJoinInr_overcategoryAmbientCone, hq₂]
  have hv₁ : positive_rightConeSliceVertex hd hr₁ = limitConeApex q₁ :=
    (positive_rightConeSliceVertex_eq he hd _ hr₁ _ rfl).trans (positive_rightConeSliceVertex_overcategoryAmbientCone q₁ hq₁)
  have hv₂ : positive_rightConeSliceVertex hd hr₂ = limitConeApex q₂ :=
    (positive_rightConeSliceVertex_eq he hd _ hr₂ _ rfl).trans (positive_rightConeSliceVertex_overcategoryAmbientCone q₂ hq₂)
  rw [positive_limitConeApexIso_eq_rightConeSliceIso hq₁ hl₁ hq₂ hl₂ hd he hr₁ hr₂ hv₁ hv₂]
  dsimp only [positive_rightConeComparisonFromSlice, Iso.trans_hom, eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [positive_rightConeSliceIso_trans]


end

end HigherToposTheory.RelativeBandFunctor

end

/-! ## The degree-one cotensor on the original Cartesian edge -/

section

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

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

open HigherToposTheory.BandedGerbeFixedBandBridge

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private structure CircleEndpointData {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) where
  q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[0 + 1 + 1] : SSet.{u + 1}) ⟶
    sliceAt X ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f)
  hq : simplicialJoinInr _ _ ≫ q = SSet.const (unbandedGerbeSliceVertex f)
  hamb : overcategoryAmbientCone (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f)) q =
    (exists_relativeCircleLimitCone hX).choose ≫ evalAtVertex f X
  hlim : IsLimitDiagram q

private def circleEndpointData {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) : CircleEndpointData hX f :=
  let H := exists_relativeCircleLimitCone_in_slice hX f
  ⟨H.choose, H.choose_spec.1, H.choose_spec.2.1, H.choose_spec.2.2⟩

private abbrev CircleEndpointData.cotensorApex {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌}
    (D : CircleEndpointData hX f) := limitConeApex D.q

private theorem circle_arrowEdgeRightDiagram_gerbe_eval {X : SSet.{u + 1}} [X.Quasicategory]
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    let sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1
    positive_arrowEdgeRightDiagram 0 sArr ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u))
        (SSet.const (unbandedGerbeSliceVertex f_u) :
          (∂Δ[0 + 1 + 1] : SSet.{u + 1}) ⟶
            sliceAt X ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u)) ∧
    positive_arrowEdgeRightDiagram 0 sArr ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u))
        (SSet.const (unbandedGerbeSliceVertex g_u) :
          (∂Δ[0 + 1 + 1] : SSet.{u + 1}) ⟶
            sliceAt X ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u)) := by
  intro sArr
  have h0 : sArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (unbandedGerbesIncl X 1).app (op ⦋0⦌) f_u := by
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sArr =
        SSet.const ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f_u) := by
      dsimp only [sArr]
      rw [← stdSimplex.δ_one_eq_const, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        s.src_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have h1 : sArr.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (unbandedGerbesIncl X 1).app (op ⦋0⦌) g_u := by
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sArr =
        SSet.const ((unbandedGerbesIncl X 1).app (op ⦋0⦌) g_u) := by
      dsimp only [sArr]
      rw [← stdSimplex.δ_zero_eq_const, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        s.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    have h3 := congrArg SSet.yonedaEquiv h2
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
  constructor
  · rw [positive_arrowEdgeRightDiagram_eval, h0, positive_overcategoryJoinDiagram_const_eq, unbandedGerbeSliceVertex]
    exact congrArg (positive_sphereRightConeProj 0 ≫ SSet.yonedaEquiv.symm ·)
      (overVertexEdgeStruct_overcategoryVertex
        (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f_u))).symm
  · rw [positive_arrowEdgeRightDiagram_eval, h1, positive_overcategoryJoinDiagram_const_eq, unbandedGerbeSliceVertex]
    exact congrArg (positive_sphereRightConeProj 0 ≫ SSet.yonedaEquiv.symm ·)
      (overVertexEdgeStruct_overcategoryVertex
        (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) g_u))).symm

private theorem circle_arrowEdgeRightDiagram_gerbe_vertex_zero {X : SSet.{u + 1}} [X.Quasicategory]
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    (positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1) ≫
      arrowEndpoint X 0).app (op ⦋0⦌) (positive_sphereRightConeVertex 0) =
      (unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u := by
  rw [(circle_arrowEdgeRightDiagram_gerbe_eval s).1]
  have h1 : (SSet.const (positive_sphereRightConeVertex 0) :
      (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone 0) ≫
      overcategoryJoinDiagram (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u))
        (SSet.const (unbandedGerbeSliceVertex f_u) :
          (∂Δ[0 + 1 + 1] : SSet.{u + 1}) ⟶
            sliceAt X ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u)) =
      SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u) := by
    rw [positive_const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
  have h2 := congrArg SSet.yonedaEquiv h1
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2

private theorem circle_arrowEdgeRightDiagram_gerbe_vertex_one {X : SSet.{u + 1}} [X.Quasicategory]
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    (positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1) ≫
      arrowEndpoint X 1).app (op ⦋0⦌) (positive_sphereRightConeVertex 0) =
      (unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u := by
  rw [(circle_arrowEdgeRightDiagram_gerbe_eval s).2]
  have h1 : (SSet.const (positive_sphereRightConeVertex 0) :
      (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone 0) ≫
      overcategoryJoinDiagram (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u))
        (SSet.const (unbandedGerbeSliceVertex g_u) :
          (∂Δ[0 + 1 + 1] : SSet.{u + 1}) ⟶
            sliceAt X ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u)) =
      SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u) := by
    rw [positive_const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
  have h2 := congrArg SSet.yonedaEquiv h1
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2

/-- Ambient limit cone on `positive_arrowEdgeRightDiagram` associated to a gerbe `f_u`. -/
private abbrev circle_gerbeAmbientCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    (f_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone 0) ⟶ X :=
  overcategoryAmbientCone (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u))
    (circleEndpointData hX f_u).q

private theorem circle_isLimitDiagram_gerbeAmbientCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    (f_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    IsLimitDiagram (circle_gerbeAmbientCone hX f_u) :=
  (isLimitDiagram_overcategory_iff _ _).1 (circleEndpointData hX f_u).hlim

private def circle_cotensorOverEdgeOfCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone 0) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R =
      positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1))
    (hlim₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1)) :
    let e := s.map (unbandedGerbesTarget X 1)
    HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (circleEndpointData hX f_u).cotensorApex) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (circleEndpointData hX g_u).cotensorApex) := by
  intro e
  let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u
  let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u
  let D_f := circleEndpointData hX f_u
  let D_g := circleEndpointData hX g_u
  let sArr := SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1
  have hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [sArr, e]
    rw [Category.assoc]
    exact SSet.yonedaEquiv_symm_comp s.edge (unbandedGerbesTarget X 1)
  have hEv := circle_arrowEdgeRightDiagram_gerbe_eval s
  have hrf : simplicialJoinInr _ _ ≫ circle_gerbeAmbientCone hX f_u =
      positive_arrowEdgeRightDiagram 0 sArr ≫ arrowEndpoint X 0 := by
    rw [hEv.1, circle_gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone, D_f.hq]
  have hrg : simplicialJoinInr _ _ ≫ circle_gerbeAmbientCone hX g_u =
      positive_arrowEdgeRightDiagram 0 sArr ≫ arrowEndpoint X 1 := by
    rw [hEv.2, circle_gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone, D_g.hq]
  have hd₀ := circle_arrowEdgeRightDiagram_gerbe_vertex_zero s
  have hd₁ := circle_arrowEdgeRightDiagram_gerbe_vertex_one s
  have hv_f : positive_rightConeSliceVertex hd₀ hrf = D_f.cotensorApex := by
    have h1 := positive_rightConeSliceVertex_overcategoryAmbientCone (m := 0) D_f.q D_f.hq
    apply (simplicialOvercategoryVertexEquiv (SSet.const S)).injective
    apply Subtype.ext
    dsimp only [CircleEndpointData.cotensorApex]
    rw [← h1]
    dsimp only [positive_rightConeSliceVertex]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
  have hv_g : positive_rightConeSliceVertex hd₁ hrg = D_g.cotensorApex := by
    have h1 := positive_rightConeSliceVertex_overcategoryAmbientCone (m := 0) D_g.q D_g.hq
    apply (simplicialOvercategoryVertexEquiv (SSet.const Y)).injective
    apply Subtype.ext
    dsimp only [CircleEndpointData.cotensorApex]
    rw [← h1]
    dsimp only [positive_rightConeSliceVertex]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
  exact homotopyCategoryMap (ArrowsOver.ofSource e)
      (eqToHom (congrArg HomotopyCategory.mk hv_f.symm) ≫
        (positive_rightConeSliceIso hd₀ hrf (circle_isLimitDiagram_gerbeAmbientCone hX f_u)
          (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])
          hlim₀).hom) ≫
    homMk (positive_rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁) ≫
    homotopyCategoryMap (ArrowsOver.ofTarget e)
      ((positive_rightConeSliceIso hd₁
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])
        hlim₁ hrg (circle_isLimitDiagram_gerbeAmbientCone hX g_u)).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hv_g))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem circle_cotensorOverEdgeOfCone_eq {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    {R₁ R₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone 0) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR₁ : simplicialJoinInr _ _ ≫ R₁ =
      positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1))
    (hlim₁ : IsLimitDiagram R₁)
    (hlim₁₀ : IsLimitDiagram (R₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (R₁ ≫ arrowEndpoint X 1))
    (hR₂ : simplicialJoinInr _ _ ≫ R₂ =
      positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1))
    (hlim₂ : IsLimitDiagram R₂)
    (hlim₂₀ : IsLimitDiagram (R₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (R₂ ≫ arrowEndpoint X 1)) :
    circle_cotensorOverEdgeOfCone hX s hR₁ hlim₁₀ hlim₁₁ =
      circle_cotensorOverEdgeOfCone hX s hR₂ hlim₂₀ hlim₂₁ := by
  dsimp only [circle_cotensorOverEdgeOfCone]
  let e := s.map (unbandedGerbesTarget X 1)
  have hNat := positive_rightConeOverEdgeOfCone_natural
    (show (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm e.edge by
      rw [Category.assoc]; exact SSet.yonedaEquiv_symm_comp s.edge (unbandedGerbesTarget X 1))
    (circle_arrowEdgeRightDiagram_gerbe_vertex_zero s) (circle_arrowEdgeRightDiagram_gerbe_vertex_one s)
    hR₁ hlim₁ hlim₁₀ hlim₁₁ hR₂ hlim₂ hlim₂₀ hlim₂₁
  rw [← positive_rightConeSliceIso_trans (r₂ := R₂ ≫ arrowEndpoint X 1) _ _ hlim₁₁
      (by rw [← Category.assoc, hR₂]) hlim₂₁ _ (circle_isLimitDiagram_gerbeAmbientCone hX g_u),
    Category.assoc, homotopyCategoryMap_comp, homotopyCategoryMap_comp,
    ← Category.assoc (homMk _), hNat, Category.assoc]
  simp only [← Category.assoc]
  congr 1; congr 1
  dsimp only [e]
  have h1 := (homotopyCategoryMap_comp (ArrowsOver.ofSource (s.map (unbandedGerbesTarget X 1)))
    (positive_rightConeSliceIso (circle_arrowEdgeRightDiagram_gerbe_vertex_zero s)
      (by rw [circle_gerbeAmbientCone, simplicialJoinInr_overcategoryAmbientCone,
        (circleEndpointData hX f_u).hq, (circle_arrowEdgeRightDiagram_gerbe_eval s).1])
      (circle_isLimitDiagram_gerbeAmbientCone hX f_u)
      (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₁])
      hlim₁₀).hom
    (positive_rightConeSliceIso (circle_arrowEdgeRightDiagram_gerbe_vertex_zero s)
      (show simplicialJoinInr _ _ ≫ (R₁ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₁])
      hlim₁₀
      (show simplicialJoinInr _ _ ≫ (R₂ ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR₂])
      hlim₂₀).hom).symm.trans
    (congrArg (homotopyCategoryMap (ArrowsOver.ofSource (s.map (unbandedGerbesTarget X 1))))
      (positive_rightConeSliceIso_trans (r₂ := R₁ ≫ arrowEndpoint X 0) _ _
        (circle_isLimitDiagram_gerbeAmbientCone hX f_u) (by rw [← Category.assoc, hR₁]) hlim₁₀ _ hlim₂₀))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans (homotopyCategoryMap_comp _ _ _).symm)

/-- Canonical cotensor morphism `D_f.cotensorApex ⟶ D_g.cotensorApex` in `h(ArrowsOver e)` induced
by an edge `s : Edge f_u g_u` of `Gerb_{m+2}(X)`. Independent of the auxiliary pointwise limit cone. -/
private def circle_cotensorOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u) :
    let e := s.map (unbandedGerbesTarget X 1)
    HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌)
        (circleEndpointData hX f_u).cotensorApex) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌)
        (circleEndpointData hX g_u).cotensorApex) :=
  let h := relativeCircleLimitCone_onEdge_endpoints hX s
  circle_cotensorOverEdgeOfCone hX s (relativeCircleLimitCone_onEdge_base_diagram hX s)
    (by rw [h.1]; exact (exists_relativeCircleLimitCone hX).choose_spec.2.2 f_u)
    (by rw [h.2]; exact (exists_relativeCircleLimitCone hX).choose_spec.2.2 g_u)

private theorem circle_cotensorOverEdge_eq_of_cone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone 0) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R =
      positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1))
    (hlim : IsLimitDiagram R)
    (hlim₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1)) :
    circle_cotensorOverEdge hX s = circle_cotensorOverEdgeOfCone hX s hR hlim₀ hlim₁ := by
  let h := relativeCircleLimitCone_onEdge_endpoints hX s
  exact circle_cotensorOverEdgeOfCone_eq hX s (relativeCircleLimitCone_onEdge_base_diagram hX s)
    (relativeCircleLimitCone_onEdge_isLimit hX s)
    (by rw [h.1]; exact (exists_relativeCircleLimitCone hX).choose_spec.2.2 f_u)
    (by rw [h.2]; exact (exists_relativeCircleLimitCone hX).choose_spec.2.2 g_u) hR hlim hlim₀ hlim₁


end

end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private theorem positive_rightConeArr_source {X : SSet.{u + 1}} {m : ℕ}
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    positive_rightConeArr R ≫ arrowEndpoint X 0 =
      SSet.yonedaEquiv.symm (arrowVertexEdge (limitConeApex R)).edge := by
  rw [positive_rightConeArr, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have hbraid : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := (Δ[1] : SSet.{u + 1})) 0 ≫
      (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [← Category.assoc, hbraid, Category.assoc, ← uncurry_natural_left]
  have hδ : stdSimplex.δ (1 : Fin 2) ≫ positive_rightConeEval R = simplicialJoinInl _ _ ≫ R := by
    have hj : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl, CosimplicialObject.δ]
      symm
      apply congrArg SSet.stdSimplex.map
      decide
    dsimp only [positive_rightConeEval]
    rw [← Category.assoc, hj, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  rw [hδ, arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
  have h := arrowVertexEquiv_yonedaEquiv_curry (uncurry (simplicialJoinInl _ _ ≫ R))
  rw [curry_uncurry] at h
  exact h.symm

private theorem positive_rightConeOverEdgeOfCone_map_source {X : SSet.{u + 1}} {m : ℕ}
    {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = positive_arrowEdgeRightDiagram m sArr)
    (hd₀ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = S)
    (hd₁ : (positive_arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (positive_sphereRightConeVertex m) = Y) :
    ((positive_rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁).map (ArrowsOver.source e)).edge =
      (arrowVertexEdge (limitConeApex R)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  dsimp only [positive_rightConeOverEdgeOfCone]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
  rw [Equiv.symm_apply_apply, ArrowsOver.source, pullback.lift_fst_assoc, positive_rightConeArr_source]

private theorem positive_rightConeSliceIso_eqToHom {X : SSet.{u + 1}} [X.Quasicategory]
    {m : ℕ} {S : X _⦋0⦌} {d : positive_sphereRightCone m ⟶ X}
    (hd : d.app (op ⦋0⦌) (positive_sphereRightConeVertex m) = S)
    {r₀ r₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (positive_sphereRightCone m) ⟶ X} (h : r₀ = r₁)
    (h₀ : simplicialJoinInr _ _ ≫ r₀ = d) (hl₀ : IsLimitDiagram r₀)
    (h₁ : simplicialJoinInr _ _ ≫ r₁ = d) (hl₁ : IsLimitDiagram r₁) :
    (positive_rightConeSliceIso hd h₀ hl₀ h₁ hl₁).hom =
      eqToHom (congrArg HomotopyCategory.mk
        (show positive_rightConeSliceVertex hd h₀ = positive_rightConeSliceVertex hd h₁ by
          subst r₁
          rfl)) := by
  subst r₁
  exact positive_rightConeSliceIso_refl hd h₀ hl₀

private theorem circle_cotensorOverEdge_map_source {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    let e := s.map (unbandedGerbesTarget X 1)
    let D_f := circleEndpointData hX f
    let D_g := circleEndpointData hX g
    let hf := ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e)
      (op ⦋0⦌)) D_f.cotensorApex
    let hg := ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source e)
      (op ⦋0⦌)) D_g.cotensorApex
    let hAf := relativeCircleApex_eq_of_ambientCone hX f D_f.hamb
    let hAg := relativeCircleApex_eq_of_ambientCone hX g D_g.hamb
    homotopyCategoryMap (ArrowsOver.source e) (circle_cotensorOverEdge hX s) =
      eqToHom (congrArg HomotopyCategory.mk (hf.trans hAf.symm)) ≫
        homMk (s.map (relativeCircleApexMap hX)) ≫
        eqToHom (congrArg HomotopyCategory.mk (hAg.trans hg.symm)) := by
  intro e D_f D_g hf hg hAf hAg
  let R := relativeCircleLimitCone_onEdge hX s
  have h₀ : R ≫ arrowEndpoint X 0 = circle_gerbeAmbientCone hX f :=
    (relativeCircleLimitCone_onEdge_endpoints hX s).1.trans D_f.hamb.symm
  have h₁ : R ≫ arrowEndpoint X 1 = circle_gerbeAmbientCone hX g :=
    (relativeCircleLimitCone_onEdge_endpoints hX s).2.trans D_g.hamb.symm
  have hedge {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
      (x : Edge a b) (y : Edge a' b') (h : x.edge = y.edge) :
      homMk x = eqToHom (congrArg HomotopyCategory.mk ha) ≫
        homMk y ≫ eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    subst a' b'
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext h]
  dsimp only [circle_cotensorOverEdge, circle_cotensorOverEdgeOfCone]
  rw [positive_rightConeSliceIso_eqToHom _ h₀.symm, positive_rightConeSliceIso_eqToHom _ h₁]
  simp only [eqToHom_trans, homotopyCategoryMap_comp]
  rw [homotopyCategoryMap_homMk]
  let w := (positive_rightConeOverEdgeOfCone
    (show (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm e.edge by
      rw [Category.assoc]
      exact SSet.yonedaEquiv_symm_comp s.edge (unbandedGerbesTarget X 1))
    (relativeCircleLimitCone_onEdge_base_diagram hX s)
    (circle_arrowEdgeRightDiagram_gerbe_vertex_zero s)
    (circle_arrowEdgeRightDiagram_gerbe_vertex_one s)).map (ArrowsOver.source e)
  let k := s.map (relativeCircleApexMap hX)
  have hw : w.edge = k.edge := (positive_rightConeOverEdgeOfCone_map_source _ _ _ _).trans
    (relativeCircleApexMap_edge_eq_coneApex hX s)
  rw [hedge (w.src_eq.symm.trans ((congrArg (X.δ 1) hw).trans k.src_eq))
    (w.tgt_eq.symm.trans ((congrArg (X.δ 0) hw).trans k.tgt_eq)) w k hw]
  simp only [homotopyCategoryMap, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl


end

end HigherToposTheory.RelativeBandFunctor

end

section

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

universe v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compute the factored sphere map using a triangle with the three specified faces. -/
private theorem circle_cotensorOverEdge_factor_from_triangle {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X 1)).edge))
    {Q_ι : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[0 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (sliceAt X ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u))}
    (hQ_ι : simplicialJoinInr _ _ ≫ Q_ι =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge (gerbeEdgeSliceEdge s P)))
    (_hQ_ι_lim : IsLimitDiagram Q_ι)
    (hQ_ι_lim₀ : IsLimitDiagram (Q_ι ≫ arrowEndpoint _ 0))
    (hQ_ι_lim₁ : IsLimitDiagram (Q_ι ≫ arrowEndpoint _ 1)) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u
    let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    let D_f := circleEndpointData hX f_u
    let D_g := circleEndpointData hX g_u
    have hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) =
        SSet.const (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) := by
      rw [← Category.assoc, D_g.hq, SSet.const_comp]
    have hApex_f : D_f.cotensorApex =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ D_f.q) :=
      rfl
    have hApex_g : P.functor.app (op ⦋0⦌) D_g.cotensorApex =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (D_g.q ≫ P.functor)) := by
      dsimp only [D_g, CircleEndpointData.cotensorApex]
      dsimp only [limitConeApex]
      exact (SSet.yonedaEquiv_comp _ P.functor).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    let e := s.map (unbandedGerbesTarget X 1)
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
        SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1),
    let c₀ := eqToHom (congrArg HomotopyCategory.mk hApex_f)
    let c₁ := (limitConeApexIso D_f.hq D_f.hlim
      (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀).hom
    let w := homMk (sphereCotensorApexEdge Q_ι)
    let b := (limitConeApexIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
      hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hApex_g.symm)
    let f₀ := c₀ ≫ c₁ ≫ w ≫ b
    P.factorOverEdge (circle_cotensorOverEdge hX s) = f₀ := by
  intro S Y _ _ D_f D_g hq_gP hApex_f hApex_g e e_ι f_s g_s τInt σ α_e hσ_tgt p_tri
    hp_tri_arrow hp_tri_interval hτInt_d2 hp_tri_d0 hp_tri_d1 hp_tri_v0 hp_tri_v1 hp_tri_v2 hδ₂ hδ₀ hδ₁ c₀ c₁ w b f₀
  let F := ArrowsOver.ofSource e
  let g₀ := homMk (P.overEdge D_g.cotensorApex)
  obtain ⟨R, hR, hRfaces⟩ := positive_exists_triangleRightCone hX 0 σ
  have hRface (k : Fin 3) : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X k) =
      positive_arrowEdgeRightDiagram 0 (stdSimplex.δ k ≫ σ) := by
    rw [← Category.assoc, hR, Category.assoc, positive_arrowEdgeRightDiagram]
    congr 1
  -- Evaluate endpoints of `positive_arrowEdgeRightDiagram 0 (stdSimplex.δ k ≫ σ)`.
  have hEnd_d2_0 : positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const f_s) := by
    have hv0 : ((SSet.yonedaEquiv.symm e_ι.edge ≫ overcategoryArrow (SSet.const S)).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0) = (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) f_s := by
      change (overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm e_ι.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [SlicePullback.edge_app_zero]
    rw [hδ₂, positive_arrowEdgeRightDiagram_eval, hv0, positive_overcategoryJoinDiagram_const_eq]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
  have hEnd_d2_1 : positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const (P.functor.app (op ⦋0⦌) g_s)) := by
    have hv1 : ((SSet.yonedaEquiv.symm e_ι.edge ≫ overcategoryArrow (SSet.const S)).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1) =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) g_s) := by
      change (overcategoryArrow (SSet.const S)).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm e_ι.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
      rw [SlicePullback.edge_app_one]
    rw [hδ₂, positive_arrowEdgeRightDiagram_eval, hv1, positive_overcategoryJoinDiagram_const_eq]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
  have hEnd_d0_0 : positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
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
    rw [hδ₀, positive_arrowEdgeRightDiagram_eval, hv0, positive_overcategoryJoinDiagram_const_eq]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
  have hEnd_d0_1 : positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const Y) (SSet.const g_s) := by
    have hv1 : ((IntervalCorrespondence.intervalEdge g_s ≫ P.square).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1) = (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_s := by
      have h := congrArg SSet.yonedaEquiv (show (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
            (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ IntervalCorrespondence.intervalEdge g_s ≫ P.square =
          SSet.const ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_s) by
        rw [← Category.assoc, ← stdSimplex.δ_zero_eq_const, SlicePullback.δ_zero_intervalEdge,
          Category.assoc, P.square_one, SSet.const_comp])
      rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    rw [hδ₀, positive_arrowEdgeRightDiagram_eval, hv1, positive_overcategoryJoinDiagram_const_eq]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [arrowVertexEdge_overcategoryArrow, Equiv.apply_symm_apply]
  have hd_20 : (positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (positive_sphereRightConeVertex 0) = S := by
    have h1 : (SSet.const (positive_sphereRightConeVertex 0) : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone 0) ≫
        (positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0) = SSet.const S := by
      rw [hEnd_d2_0, positive_const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hd_21 : (positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (positive_sphereRightConeVertex 0) = S := by
    have h1 : (SSet.const (positive_sphereRightConeVertex 0) : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone 0) ≫
        (positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1) = SSet.const S := by
      rw [hEnd_d2_1, positive_const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hd_00 : (positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (positive_sphereRightConeVertex 0) = S := by
    have h1 : (SSet.const (positive_sphereRightConeVertex 0) : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone 0) ≫
        (positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0) = SSet.const S := by
      rw [hEnd_d0_0, positive_const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hd_01 : (positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (positive_sphereRightConeVertex 0) = Y := by
    have h1 : (SSet.const (positive_sphereRightConeVertex 0) : (Δ[0] : SSet.{u + 1}) ⟶ positive_sphereRightCone 0) ≫
        (positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1) = SSet.const Y := by
      rw [hEnd_d0_1, positive_const_sphereRightConeVertex, simplicialJoinInr_overcategoryJoinDiagram]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  refine (P.eq_factorOverEdge (f := e) (u := D_f.cotensorApex) (v := D_g.cotensorApex)
    (circle_cotensorOverEdge hX s) (χ := f₀) ?_).symm
  change homotopyCategoryMap F f₀ ≫ g₀ = circle_cotensorOverEdge hX s
  have hR₁ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 1) =
      positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1) := by
    rw [← hδ₁]; exact hRface 1
  have hCotensor := circle_cotensorOverEdge_eq_of_cone hX s hR₁
    (hRfaces 1).1 (hRfaces 1).2.1 (hRfaces 1).2.2
  refine Eq.trans (b := circle_cotensorOverEdgeOfCone hX s hR₁ (hRfaces 1).2.1 (hRfaces 1).2.2)
    ?_ hCotensor.symm
  have hEnd_d1_0 : positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const f_s) := by
    rw [hδ₁]; exact (circle_arrowEdgeRightDiagram_gerbe_eval s).1
  have hEnd_d1_1 : positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const Y) (SSet.const g_s) := by
    rw [hδ₁]; exact (circle_arrowEdgeRightDiagram_gerbe_eval s).2
  have hR0eq : (R ≫ triangleFace X 2) ≫ arrowEndpoint X 0 = (R ≫ triangleFace X 1) ≫ arrowEndpoint X 0 := by
    rw [Category.assoc, Category.assoc,
      positive_triangleFace_comp_arrowEndpoint_eq X 2 0 0 (by decide),
      positive_triangleFace_comp_arrowEndpoint_eq X 1 0 0 (by decide)]
  have hR1eq : (R ≫ triangleFace X 2) ≫ arrowEndpoint X 1 = (R ≫ triangleFace X 0) ≫ arrowEndpoint X 0 := by
    rw [Category.assoc, Category.assoc,
      positive_triangleFace_comp_arrowEndpoint_eq X 2 1 1 (by decide),
      positive_triangleFace_comp_arrowEndpoint_eq X 0 0 1 (by decide)]
  have hR2eq : (R ≫ triangleFace X 0) ≫ arrowEndpoint X 1 = (R ≫ triangleFace X 1) ≫ arrowEndpoint X 1 := by
    rw [Category.assoc, Category.assoc,
      positive_triangleFace_comp_arrowEndpoint_eq X 0 1 2 (by decide),
      positive_triangleFace_comp_arrowEndpoint_eq X 1 1 2 (by decide)]
  have hComp_01_src : ArrowsOver.ofSource (Edge.id S) ≫ ArrowsOverTriangle.ofEdge₀₁ α_e ≫ p_tri =
      ArrowsOver.ofSource e := by
    rw [← Category.assoc, ArrowsOverTriangle.ofSource_comp_ofEdge₀₁, hp_tri_v0]
  have hComp_01_tgt : ArrowsOver.ofTarget (Edge.id S) ≫ ArrowsOverTriangle.ofEdge₀₁ α_e ≫ p_tri =
      ArrowsOver.ofSource e := by
    rw [← Category.assoc, ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁, hp_tri_v1]
  let d₂₀ := positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0
  let d₂₁ := positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1
  let d₀₀ := positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 0
  let d₀₁ := positive_arrowEdgeRightDiagram 0 (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1
  let d₁₀ := positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1) ≫
    arrowEndpoint X 0
  let d₁₁ := positive_arrowEdgeRightDiagram 0 (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1) ≫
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
  let hd₁₀ := circle_arrowEdgeRightDiagram_gerbe_vertex_zero s
  let hd₁₁ := circle_arrowEdgeRightDiagram_gerbe_vertex_one s
  have ht₂ : (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm (Edge.id S).edge := by
    rw [Category.assoc, hσ_tgt, ArrowsOverTriangle.δ₂_comp_simplex α_e]
  have ht₀ : (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc, hσ_tgt, ArrowsOverTriangle.δ₀_comp_simplex α_e]
  have ht₁ : (SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1) ≫ arrowEndpoint X 1 =
      SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc]
    exact SSet.yonedaEquiv_symm_comp s.edge (unbandedGerbesTarget X 1)
  let u₂ := homMk (positive_rightConeOverEdgeOfCone ht₂ (hRface 2) hd_20 hd_21)
  let u₀ := homMk (positive_rightConeOverEdgeOfCone ht₀ (hRface 0) hd_00 hd_01)
  let u₁ := homMk (positive_rightConeOverEdgeOfCone ht₁ hR₁ hd₁₀ hd₁₁)
  let G := ArrowsOver.ofTarget e
  let J := ArrowsOverTriangle.ofEdge₀₁ α_e ≫ p_tri
  have hap {A B D : SSet.{u + 1}} {K : A ⟶ B} {L : B ⟶ D} {M : A ⟶ D}
      (h : K ≫ L = M) (v : A _⦋0⦌) :
      L.app (op ⦋0⦌) (K.app (op ⦋0⦌) v) = M.app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v
  let u₂' := eqToHom (congrArg HomotopyCategory.mk (hap hComp_01_src
      (positive_rightConeSliceVertex hd_20 hr₂₀)).symm) ≫
    homotopyCategoryMap J u₂ ≫
    eqToHom (congrArg HomotopyCategory.mk (hap hComp_01_tgt (positive_rightConeSliceVertex hd_21 hr₂₁)))
  let cast {A B : SSet.{u + 1}} (K : A ⟶ B) {a b : A _⦋0⦌} (h : a = b) :=
    castVertex K h
  let hv₀ := positive_rightConeSliceVertex_eq (hEnd_d2_0.trans (circle_arrowEdgeRightDiagram_gerbe_eval s).1.symm)
    hd_20 hd₁₀ hr₂₀ hr₁₀ hR0eq
  let hv₁ := positive_rightConeSliceVertex_eq (hEnd_d2_1.trans hEnd_d0_0.symm)
    hd_21 hd_00 hr₂₁ hr₀₀ hR1eq
  let hv₂ := positive_rightConeSliceVertex_eq (hEnd_d0_1.trans (circle_arrowEdgeRightDiagram_gerbe_eval s).2.symm)
    hd_01 hd₁₁ hr₀₁ hr₁₁ hR2eq
  have hComp_e : u₂' ≫ cast F hv₁ ≫ u₀ =
      cast F hv₀ ≫ u₁ ≫ cast G hv₂.symm := by
    exact positive_projected_rightConeOverEdgeOfCone_comp α_e σ hσ_tgt p_tri
      hp_tri_v0 hp_tri_v1 hp_tri_v2 hp_tri_d0 hp_tri_d1 R hR hδ₁ ht₂ ht₀ ht₁
      (hRface 2) (hRface 0) hR₁ hd_20 hd_21 hd_00 hd_01 hd₁₀ hd₁₁
      hComp_01_src hComp_01_tgt hv₀ hv₁ hv₂

  let hApex_g' : D_g.cotensorApex = limitConeApex D_g.q := rfl
  let i₂₀ := positive_rightConeComparisonFromSlice (m := 0) D_f.hq D_f.hlim hd_20 hEnd_d2_0 hr₂₀ (hRfaces 2).2.1 hApex_f.symm
  let i₂₁ := positive_rightConeComparisonFromSlice (m := 0) hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) hd_21 hEnd_d2_1
    hr₂₁ (hRfaces 2).2.2 hApex_g.symm
  let i₀₀ := positive_rightConeComparisonFromSlice (m := 0) hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) hd_00 hEnd_d0_0
    hr₀₀ (hRfaces 0).2.1 hApex_g.symm
  let i₀₁ := positive_rightConeComparisonFromSlice (m := 0) D_g.hq D_g.hlim hd_01 hEnd_d0_1 hr₀₁ (hRfaces 0).2.2 hApex_g'.symm
  let i₁₀ := positive_rightConeComparisonFromSlice (m := 0) D_f.hq D_f.hlim hd₁₀ (circle_arrowEdgeRightDiagram_gerbe_eval s).1
    hr₁₀ (hRfaces 1).2.1 hApex_f.symm
  let i₁₁ := positive_rightConeComparisonFromSlice (m := 0) D_g.hq D_g.hlim hd₁₁ (circle_arrowEdgeRightDiagram_gerbe_eval s).2
    hr₁₁ (hRfaces 1).2.2 hApex_g'.symm
  let j₂₀ := positive_rightConeComparisonFromSlice (m := 0) (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀
    hd_20 hEnd_d2_0 hr₂₀ (hRfaces 2).2.1 rfl
  let j₂₁ := positive_rightConeComparisonFromSlice (m := 0) (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
    hd_21 hEnd_d2_1 hr₂₁ (hRfaces 2).2.2 rfl
  have hP : homMk (P.overEdge D_g.cotensorApex) ≫ homotopyCategoryMap G i₀₁.hom =
      homotopyCategoryMap F i₀₀.hom ≫ u₀ :=
    positive_rightConeOverEdgeOfCone_pullback_face P D_g.hq D_g.hlim hApex_g'.symm hδ₀ ht₀ (hRface 0)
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
    positive_rightConeOverEdgeOfCone_slice_face e_ι hQ_ι hQ_ι_lim₀ hQ_ι_lim₁ hδ₂ ht₂ (hRface 2)
      (hRfaces 2).1 (hRfaces 2).2.1 (hRfaces 2).2.2 hd_20 hd_21 hEnd_d2_0 hEnd_d2_1
      J hJArrow hJInterval hComp_01_src hComp_01_tgt
  have hMatch₀ : i₂₀.hom ≫ eqToHom (congrArg HomotopyCategory.mk hv₀) = i₁₀.hom :=
    (positive_rightConeComparisonFromSlice_match D_f.hq D_f.hlim hd_20 hd₁₀ hEnd_d2_0
      (circle_arrowEdgeRightDiagram_gerbe_eval s).1 hr₂₀ (hRfaces 2).2.1 hr₁₀ (hRfaces 1).2.1
      hR0eq hApex_f.symm).1
  have hMatch₁ : i₂₁.inv ≫ i₀₀.hom = eqToHom (congrArg HomotopyCategory.mk hv₁) :=
    (positive_rightConeComparisonFromSlice_match hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) hd_21 hd_00
      hEnd_d2_1 hEnd_d0_0 hr₂₁ (hRfaces 2).2.2 hr₀₀ (hRfaces 0).2.1 hR1eq hApex_g.symm).2.1
  have hMatch₂ : eqToHom (congrArg HomotopyCategory.mk hv₂.symm) ≫ i₀₁.inv = i₁₁.inv :=
    (positive_rightConeComparisonFromSlice_match D_g.hq D_g.hlim hd_01 hd₁₁ hEnd_d0_1
      (circle_arrowEdgeRightDiagram_gerbe_eval s).2 hr₀₁ (hRfaces 0).2.2 hr₁₁ (hRfaces 1).2.2
      hR2eq hApex_g'.symm).2.2
  have hCoerce₀ : eqToHom (congrArg HomotopyCategory.mk hApex_f) ≫
      (limitConeApexIso D_f.hq D_f.hlim (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀).hom ≫
      j₂₀.hom = i₂₀.hom := by
    have h := positive_limitConeApexIso_comp_rightConeComparisonFromSlice D_f.hq D_f.hlim
      (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀ hd_20 hEnd_d2_0 hr₂₀ (hRfaces 2).2.1
      hApex_f.symm rfl
    simpa only [eqToHom_refl, Category.id_comp] using h
  have hCoerce₁ :
      (limitConeApexIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
        hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hApex_g.symm) ≫ i₂₁.hom = j₂₁.hom := by
    have h := positive_limitConeApexIso_comp_rightConeComparisonFromSlice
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
  have hCone : circle_cotensorOverEdgeOfCone hX s hR₁ (hRfaces 1).2.1 (hRfaces 1).2.2 =
      homotopyCategoryMap F i₁₀.hom ≫ u₁ ≫ homotopyCategoryMap G i₁₁.inv := by
    dsimp only [circle_cotensorOverEdgeOfCone, i₁₀, i₁₁, positive_rightConeComparisonFromSlice, Iso.trans_hom, Iso.trans_inv,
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
      (d₀ := objF (positive_rightConeSliceVertex hd_20 hr₂₀))
      (d₁ := objF (positive_rightConeSliceVertex hd_21 hr₂₁))
      (d₂ := objF (positive_rightConeSliceVertex hd_00 hr₀₀))
      (d₃ := objG (positive_rightConeSliceVertex hd_01 hr₀₁))
      (d₄ := objF (positive_rightConeSliceVertex hd₁₀ hr₁₀))
      (d₅ := objG (positive_rightConeSliceVertex hd₁₁ hr₁₁))
      (homotopyCategoryMap F f₀) g₀ (homotopyCategoryMap F i₂₀.hom)
      (BandedGerbeCompatibility.homotopyCategoryMapIso F i₂₁) (homotopyCategoryMap F i₀₀.hom)
      (BandedGerbeCompatibility.homotopyCategoryMapIso G i₀₁) (homotopyCategoryMap F i₁₀.hom)
      (homotopyCategoryMap G i₁₁.inv) u₀ u₁ u₂' (cast F hv₀) (cast F hv₁) (cast G hv₂.symm)
      hNormalized hP hHead hMid hTail hComp_e
  exact Eq.trans (b := homotopyCategoryMap F i₁₀.hom ≫ u₁ ≫ homotopyCategoryMap G i₁₁.inv)
    hGlued hCone.symm


set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Key factorization equation (`circle_cotensorOverEdge_factorOverEdge`):**
For any edge `s : Edge f_u g_u` of `Gerb_{m+2}(X)` over `e : Edge S Y`, any slice pullback `P`
along `e`, and any pointwise sphere-cotensor arrow cone `Q_ι` in `X_{/S}` over the slice isomorphism
`e_ι = gerbeEdgeSliceMap s P : f_s ⟶ P.functor g_s`, `P.factorOverEdge (circle_cotensorOverEdge hX s)`
is identified in `h(X_{/S})` with `homMk (sphereCotensorApexEdge Q_ι)` conjugated by the canonical
`limitConeApexIso`s! -/
private theorem circle_cotensorOverEdge_factorOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f_u g_u : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f_u g_u)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u))
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X 1)).edge))
    {Q_ι : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[0 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (sliceAt X ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u))}
    (hQ_ι : simplicialJoinInr _ _ ≫ Q_ι =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge (gerbeEdgeSliceEdge s P)))
    (hQ_ι_lim : IsLimitDiagram Q_ι)
    (hQ_ι_lim₀ : IsLimitDiagram (Q_ι ≫ arrowEndpoint _ 0))
    (hQ_ι_lim₁ : IsLimitDiagram (Q_ι ≫ arrowEndpoint _ 1)) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f_u
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g_u
    let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    let D_f := circleEndpointData hX f_u
    let D_g := circleEndpointData hX g_u
    have hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) =
        SSet.const (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g_u)) := by
      rw [← Category.assoc, D_g.hq, SSet.const_comp]
    have hApex_f : D_f.cotensorApex =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ D_f.q) :=
      rfl
    have hApex_g : P.functor.app (op ⦋0⦌) D_g.cotensorApex =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (D_g.q ≫ P.functor)) := by
      dsimp only [D_g, CircleEndpointData.cotensorApex]
      dsimp only [limitConeApex]
      exact (SSet.yonedaEquiv_comp _ P.functor).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    P.factorOverEdge (circle_cotensorOverEdge hX s) =
      eqToHom (congrArg HomotopyCategory.mk hApex_f) ≫
        (limitConeApexIso D_f.hq D_f.hlim (sphereCotensorArrowCone_base_zero hQ_ι) hQ_ι_lim₀).hom ≫
        homMk (sphereCotensorApexEdge Q_ι) ≫
        (limitConeApexIso (sphereCotensorArrowCone_base_one hQ_ι) hQ_ι_lim₁
          hq_gP (P.isLimitDiagram_comp_functor D_g.hlim)).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hApex_g.symm) := by
  intro S Y _ _ D_f D_g hq_gP hApex_f hApex_g
  let e := s.map (unbandedGerbesTarget X 1)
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
      SSet.yonedaEquiv.symm s.edge ≫ unbandedGerbesIncl X 1 := by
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
  exact circle_cotensorOverEdge_factor_from_triangle hX s P hQ_ι hQ_ι_lim hQ_ι_lim₀ hQ_ι_lim₁
    τInt σ α_e hσ_tgt p_tri hp_tri_arrow hp_tri_interval hτInt_d2 hp_tri_d0 hp_tri_d1
    hp_tri_v0 hp_tri_v1 hp_tri_v2 hδ₂ hδ₀ hδ₁


end

end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.RelativeBandFunctor
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.BandedGerbeFixedBandBridge

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The exact projected comparison needed on an original coherent
degree-one gerbe edge. The three comparisons are induced by the specified
limit cones and the geometric inverse image of the target cone. -/
private def RelativeCircleApexFactorization {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X 1)).edge)) : Prop :=
  let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
  let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
  let XS := sliceAt X S
  let XY := sliceAt X Y
  letI : XS.Quasicategory := quasicategory_simplicialOvercategory _
  letI : XY.Quasicategory := quasicategory_simplicialOvercategory _
  let J_S := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let fCone := exists_relativeCircleLimitCone_in_slice hX f
  let gCone := exists_relativeCircleLimitCone_in_slice hX g
  let fApex := relativeCircleApex_eq_of_ambientCone hX f fCone.choose_spec.2.1
  let gApex := relativeCircleApex_eq_of_ambientCone hX g gCone.choose_spec.2.1
  let e := gerbeEdgeSliceEdge s P
  ∀ {Q : simplicialLeftCone (∂Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj XS}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
    (_hlQ : IsLimitDiagram Q) (hl₀ : IsLimitDiagram (Q ≫ arrowEndpoint XS 0))
    (hl₁ : IsLimitDiagram (Q ≫ arrowEndpoint XS 1)),
  have hP : simplicialJoinInr _ _ ≫ (gCone.choose ≫ P.functor) =
      SSet.const (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g)) := by
    rw [← Category.assoc, gCone.choose_spec.1, SSet.const_comp]
    rfl
  have hapex : P.functor.app (op ⦋0⦌) (limitConeApex gCone.choose) =
      limitConeApex (gCone.choose ≫ P.functor) :=
    (SSet.yonedaEquiv_comp _ P.functor).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  let i₀ := limitConeApexIso fCone.choose_spec.1 fCone.choose_spec.2.2
    (sphereCotensorArrowCone_base_zero hQ) hl₀
  let i₁ := limitConeApexIso (sphereCotensorArrowCone_base_one hQ) hl₁
    hP (P.isLimitDiagram_comp_functor gCone.choose_spec.2.2)
  homMk (s.map (relativeCircleApexMap hX)) =
    eqToHom (congrArg HomotopyCategory.mk fApex) ≫
      J_S.map (i₀.hom ≫ homMk (sphereCotensorApexEdge Q) ≫ i₁.hom ≫
        eqToHom (congrArg HomotopyCategory.mk hapex.symm)) ≫
      homMk (P.edge (limitConeApex gCone.choose)) ≫
      eqToHom (congrArg HomotopyCategory.mk gApex.symm)


end

end HigherToposTheory.BandedGerbeFixedBandBridge

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.RelativeBandFunctor

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem projectedFactorOverEdge {X : SSet.{u + 1}} [X.Quasicategory]
    {S Y a b : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge))
    {v₀ : (sliceAt X S) _⦋0⦌} {v₁ : (sliceAt X Y) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) v₀) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌) v₁))
    (k : Edge a b)
    (ha : a = (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) v₀)
    (hb : b = (simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌) v₁)
    (hψ : homotopyCategoryMap (ArrowsOver.source e) ψ =
        eqToHom (congrArg HomotopyCategory.mk
          ((ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) v₀).trans ha.symm)) ≫
        homMk k ≫ eqToHom (congrArg HomotopyCategory.mk
          (hb.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source e) (op ⦋0⦌)) v₁).symm))) :
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    homMk k = eqToHom (congrArg HomotopyCategory.mk ha) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        (P.factorOverEdge ψ) ≫ homMk (P.edge v₁) ≫
      eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨w, hw⟩ := exists_edge_of_homotopyCategory_hom ψ
  have H := slicePullback_factorOverEdge_comp_edge P w
  rw [← homotopyCategoryMap_homMk, hw, hψ] at H
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at H
  have H' := congrArg (fun f ↦ eqToHom (congrArg HomotopyCategory.mk ha) ≫
    f ≫ eqToHom (congrArg HomotopyCategory.mk hb.symm)) H
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id] using H'.symm


end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCircleApexFactorization {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X 1)).edge)) :
    RelativeCircleApexFactorization hX s P := by
  intro Q hQ hlQ hl₀ hl₁ hP hapex i₀ i₁
  have fApex := relativeCircleApex_eq_of_ambientCone hX f (circleEndpointData hX f).hamb
  have gApex := relativeCircleApex_eq_of_ambientCone hX g (circleEndpointData hX g).hamb
  have hproj := projectedFactorOverEdge P (circle_cotensorOverEdge hX s)
    (s.map (relativeCircleApexMap hX)) fApex gApex
    (circle_cotensorOverEdge_map_source hX s)
  rw [circle_cotensorOverEdge_factorOverEdge hX s P hQ hlQ hl₀ hl₁] at hproj
  dsimp only [i₀, i₁, circleEndpointData, CircleEndpointData.cotensorApex] at hproj ⊢
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hproj ⊢
  exact hproj


end

end HigherToposTheory.RelativeBandFunctor

end

/-! ## Geometric comparison of fixed degree-one markings -/

section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.GerbeCohomologyClassification
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the genuine geometric pullback of the target banding, the canonical
relative marking equation is equivalent to the fixed-band identity. -/
private theorem circleSliceMarking_comp_iff_inducedSliceEndOfBanding_geometric
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X 1)).edge)) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    let XS := sliceAt X S
    let XY := sliceAt X Y
    let fₛ := unbandedGerbeSliceVertex f
    let gᵧ := unbandedGerbeSliceVertex g
    let gₛ := P.functor.app (op ⦋0⦌) gᵧ
    ∀ [XS.Quasicategory] [XY.Quasicategory]
        [CartesianMonoidalCategory XS.HomotopyCategory] [CartesianMonoidalCategory XY.HomotopyCategory]
        (A : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A.val)]
        (B : (truncatedObjects 0 XY : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk B.val)]
        {qf : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqf : simplicialJoinInr _ _ ≫ qf = coprod.desc (SSet.const fₛ) (SSet.const A.val))
        (hlf : IsLimitDiagram qf)
        {pf₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) fₛ}
        {pf₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) A.val}
        (hf₁ : SSet.yonedaEquiv.symm pf₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qf)
        (hf₂ : SSet.yonedaEquiv.symm pf₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qf)
        {qg : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XY}
        (hqg : simplicialJoinInr _ _ ≫ qg = coprod.desc (SSet.const gᵧ) (SSet.const B.val))
        (hlg : IsLimitDiagram qg)
        {pg₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) gᵧ}
        {pg₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) B.val}
        (hg₁ : SSet.yonedaEquiv.symm pg₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg)
        (hg₂ : SSet.yonedaEquiv.symm pg₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg)
        {qp : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqp : simplicialJoinInr _ _ ≫ qp = coprod.desc (SSet.const gₛ) (SSet.const A.val))
        (hlp : IsLimitDiagram qp)
        {pp₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) gₛ}
        {pp₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) A.val}
        (hp₁ : SSet.yonedaEquiv.symm pp₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qp)
        (hp₂ : SSet.yonedaEquiv.symm pp₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qp)
        (bf : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0 fₛ A hqf hlf hf₁ hf₂)
        (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0 gᵧ B hqg hlg hg₁ hg₂)
        (φ : GeometricMorphism.{u, u + 1} XS XY) (hφ : φ.inverseImage = P.functor)
        (a : (SSet.mapHomotopyCategory P.functor).obj (HomotopyCategory.mk B.val) ≅
          HomotopyCategory.mk A.val)
        (ha : letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
            hφ ▸ preservesFiniteProducts_inverseImage φ
          letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts _
          letI := (SSet.mapHomotopyCategory P.functor).grpObjObj (G := HomotopyCategory.mk B.val)
          IsMonHom a.hom)
        [cart : CartesianMonoidalCategory (sliceAt XS gₛ).HomotopyCategory],
      let D_f := circleEndpointData hX f
      let D_g := circleEndpointData hX g
      let bp := gerbeBanding_slicePullback_aux φ A B gᵧ hqg hlg hg₁ hg₂ bg P.functor hφ
        a ha hqp hlp hp₁ hp₂ (cart := cart)
      let J_f := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const fₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS))
      let J_g := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const gᵧ : (Δ[0] : SSet.{u + 1}) ⟶ XY))
      let β_f := J_f.map bf.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex pf₁)) ≫ homMk pf₂
      let β_g := J_g.map bg.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex pg₁)) ≫ homMk pg₂
      let a₀ := apexCoefficientMap bf.piData β_f D_f.hq D_f.hlim
      let a₁ := apexCoefficientMap bg.piData β_g D_g.hq D_g.hlim
      P.factorOverEdge (circle_cotensorOverEdge hX s) ≫ homotopyCategoryMap P.functor a₁ ≫ a.hom = a₀ ↔
        inducedSliceEndOfBanding (isInfinityTopos_simplicialOvercategory hX S) A hqf hlf hf₁ hf₂
          hqp hlp hp₁ hp₂ bf bp (homMk (gerbeEdgeSliceEdge s P)) = 𝟙 _ := by
  intro S Y XS XY fₛ gᵧ gₛ _ _ _ _ A _ B _
    qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg φ hφ a ha cart D_f D_g bp J_f J_g β_f β_g a₀ a₁
  let J_p := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const gₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS))
  let β_p := J_p.map bp.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex pp₁)) ≫ homMk pp₂
  have hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) = SSet.const gₛ := by
    rw [← Category.assoc, D_g.hq, SSet.const_comp]
  let hl_gP := P.isLimitDiagram_comp_functor D_g.hlim
  have d_gP : P.functor.app (op ⦋0⦌) (limitConeApex D_g.q) = limitConeApex (D_g.q ≫ P.functor) :=
    (SSet.yonedaEquiv_comp _ P.functor).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  let a₁' := apexCoefficientMap bp.piData β_p hq_gP hl_gP
  have hGeo := gerbeBanding_slicePullback_aux_apexCoefficientMap φ hqg hlg hg₁ hg₂ bg
    A P.functor hφ a ha hqp hlp hp₁ hp₂ D_g.hq D_g.hlim hl_gP
  change eqToHom (congrArg HomotopyCategory.mk d_gP) ≫ a₁' =
    homotopyCategoryMap P.functor a₁ ≫ a.hom at hGeo
  have hTarget : eqToHom (congrArg HomotopyCategory.mk d_gP.symm) ≫
      homotopyCategoryMap P.functor a₁ ≫ a.hom = a₁' := by
    rw [← hGeo, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let e := gerbeEdgeSliceEdge s P
  let hXS := isInfinityTopos_simplicialOvercategory hX S
  obtain ⟨Q, hQ, hlQ, hl₀, hl₁⟩ := exists_sphereCotensorArrowCone hXS 1 e
  obtain ⟨P_e⟩ := nonempty_slicePullback hXS.connectivityAmbient.isCartesianFibration e
  have hconn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) fₛ :=
    (isGerbe_unbandedGerbeSliceVertex hX f).isNConnectiveObject
  let hq₀ := sphereCotensorArrowCone_base_zero hQ
  let hq₁ := sphereCotensorArrowCone_base_one hQ
  let c_f := limitConeApexIso D_f.hq D_f.hlim hq₀ hl₀
  let c_g := limitConeApexIso hq₁ hl₁ hq_gP hl_gP
  let w := homMk (sphereCotensorApexEdge Q)
  have hCross : c_g.hom ≫ a₁' = apexCoefficientMap bp.piData β_p hq₁ hl₁ :=
    limitConeApexIso_comp_apexCoefficientMap bp.piData β_p hq₁ hl₁ hq_gP hl_gP
  have hSource : c_f.hom ≫ apexCoefficientMap bf.piData β_f hq₀ hl₀ = a₀ :=
    limitConeApexIso_comp_apexCoefficientMap bf.piData β_f D_f.hq D_f.hlim hq₀ hl₀
  have hLeft : P.factorOverEdge (circle_cotensorOverEdge hX s) ≫ homotopyCategoryMap P.functor a₁ ≫ a.hom =
      c_f.hom ≫ w ≫ apexCoefficientMap bp.piData β_p hq₁ hl₁ := by
    rw [circle_cotensorOverEdge_factorOverEdge hX s P hQ hlQ hl₀ hl₁]
    change (𝟙 _ ≫ c_f.hom ≫ w ≫ c_g.hom ≫ eqToHom (congrArg HomotopyCategory.mk d_gP.symm)) ≫
      homotopyCategoryMap P.functor a₁ ≫ a.hom = _
    simp only [Category.id_comp, Category.assoc]
    rw [hTarget, hCross]
  rw [hLeft, ← hSource]
  apply (cancel_epi c_f.hom).trans
  exact (inducedSliceEndOfBanding_eq_id_iff_apexCoefficientMap
    hXS hconn A hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂
      bf bp (homMk e) rfl P_e hQ hlQ hl₀ hl₁).symm


end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeBandFunctor

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem relativeCircleMarkEquation_iff_slice {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X 1)).edge)) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    let v₀ := (circleEndpointData hX f).cotensorApex
    let v₁ := (circleEndpointData hX g).cotensorApex
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    ∀ {A : X _⦋0⦌} {q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
      (hq₀ : simplicialJoinInr _ _ ≫ q₀ = coprod.desc (SSet.const S) (SSet.const A))
      (hl₀ : IsLimitDiagram q₀)
      {p₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) S}
      {r₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) A}
      (hp₀ : SSet.yonedaEquiv.symm p₀.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₀)
      (hr₀ : SSet.yonedaEquiv.symm r₀.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₀)
      (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) Y)
      (r₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) A)
      (μ₀ : HomotopyCategory.mk v₀ ⟶ HomotopyCategory.mk (overcategoryVertex p₀))
      (μ₁ : HomotopyCategory.mk v₁ ⟶ HomotopyCategory.mk (overcategoryVertex p₁)),
    let J₀ := simplicialOvercategoryProjection (SSet.const S)
    let J₁ := simplicialOvercategoryProjection (SSet.const Y)
    let hAf := relativeCircleApex_eq_of_ambientCone hX f (circleEndpointData hX f).hamb
    let hAg := relativeCircleApex_eq_of_ambientCone hX g (circleEndpointData hX g).hamb
    let k₀ := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₀)) ≫ homMk r₀
    let k₁ := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk r₁
    let ψ := P.factorOverEdge (circle_cotensorOverEdge hX s)
    homMk (s.map (relativeCircleApexMap hX)) ≫
      eqToHom (congrArg HomotopyCategory.mk hAg) ≫ homotopyCategoryMap J₁ μ₁ ≫ k₁ =
        eqToHom (congrArg HomotopyCategory.mk hAf) ≫ homotopyCategoryMap J₀ μ₀ ≫ k₀ ↔
      ψ ≫ homotopyCategoryMap P.functor μ₁ ≫
        pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀ = μ₀ := by
  intro S Y v₀ v₁ A q₀ q₁ hq₀ hl₀ p₀ r₀ hp₀ hr₀ p₁ r₁ μ₀ μ₁ J₀ J₁ hAf hAg k₀ k₁ ψ
  have h := projectedFactorOverEdge P (circle_cotensorOverEdge hX s)
    (s.map (relativeCircleApexMap hX)) hAf hAg (circle_cotensorOverEdge_map_source hX s)
  rw [h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ((cancel_epi (eqToHom (congrArg HomotopyCategory.mk hAf))).trans ?_)
  exact projectedConstantMark_eq_iff P ψ hq₀ hl₀ hp₀ hr₀ p₁ r₁ μ₀ μ₁


end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.RelativeBandFunctor
open LeanFormalizations.Quasicategories (arrowEndpoint simplicialJoinAssociator simplicialJoinInl_comp_associator)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.BandedGerbeFixedBandBridge

noncomputable section

/-- A coefficient map on a chosen circle apex in a gerbe slice gives a
mark on the original vertex in the coherent apex pullback. -/
private def relativeCircleVertexOfApexMark {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
    {A : X.HomotopyCategory} (μ : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ A) :
    (bandedGerbesPullback 1 (relativeCircleMarkingClassifier hX) (Over.forget A)) _⦋0⦌ :=
  bandedGerbeVertexOfMark (relativeCircleMarkingClassifier hX) f
    (eqToHom (relativeCircleMarkingClassifier_obj hX f) ≫ μ)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCircleMarkOfVertex_vertexOfApexMark {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
    {A : X.HomotopyCategory} (μ : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ A) :
    let χ := relativeCircleMarkingClassifier hX
    let a := relativeCircleVertexOfApexMark hX f μ
    let μ' := eqToHom (relativeCircleMarkingClassifier_obj hX f) ≫ μ
    let hf := bandedGerbeVertexOfMark_fst χ f μ'
    eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) v)) hf.symm) ≫
        relativeCircleMarkOfVertex hX A a = μ := by
  intro χ a μ' hf
  let aMark : Over A := ((pullback.snd χ (nerveMap (Over.forget A))).app (op ⦋0⦌) a).obj 0
  have hOver : aMark = Over.mk μ' := bandedGerbeVertexOfMark_snd χ f μ'
  have over_hom {p q : Over A} (h : p = q) :
      p.hom = eqToHom (congrArg Over.left h) ≫ q.hom := by
    subst q
    simp
  have hHom : aMark.hom = eqToHom (congrArg Over.left hOver) ≫ μ' := over_hom hOver
  dsimp only [relativeCircleMarkOfVertex]
  change _ ≫ _ ≫ aMark.hom = μ
  rw [hHom]
  dsimp only [μ']
  have cancel {x₀ x₁ x₂ x₃ : X.HomotopyCategory}
      (h₀ : x₀ = x₁) (h₁ : x₁ = x₂) (h₂ : x₂ = x₃)
      (h₃ : x₃ = x₀) (m : x₀ ⟶ A) :
      eqToHom h₀ ≫ eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ m = m := by
    subst x₁ x₂ x₃
    simp
  exact cancel _ _ _ _ μ


set_option backward.isDefEq.respectTransparency false in
/-- The supplied degree-one banding determines a coefficient marking of
the relative circle apex, followed by the projection of the coefficient
from the base slice. -/
private def relativeCircleApexMarkOfBanding {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
    {A : X.HomotopyCategory} :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f)
    let XS := sliceAt X S
    let v := overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f))
    ∀ [XS.Quasicategory] [CartesianMonoidalCategory XS.HomotopyCategory]
    (B : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk B.val)]
    {qB : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ XS}
    (hqB : simplicialJoinInr _ _ ≫ qB = coprod.desc (SSet.const v) (SSet.const B.val))
    (hlB : IsLimitDiagram qB)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qB)) v}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qB)) B.val}
    (hp₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qB)
    (hp₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qB)
    (_band : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0 v B hqB hlB hp₁ hp₂)
    (_proj : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk B.val) ⟶ A),
    HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ A := by
  intro S XS v _ _ B _ qB hqB hlB p₁ p₂ hp₁ hp₂ band proj
  let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let J_v := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ XS))
  let β := J_v.map band.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
  let cone := exists_relativeCircleLimitCone_in_slice hX f
  exact eqToHom (congrArg HomotopyCategory.mk (relativeCircleApex_eq_of_ambientCone hX f cone.choose_spec.2.1)) ≫
    J.map (apexCoefficientMap band.piData β cone.choose_spec.1 cone.choose_spec.2.2) ≫ proj

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The vertex mark from a supplied banding is computed using any circle
limit cone in the slice. This allows the comparison on a coherent edge to
use the simultaneous geometric cone. -/
private theorem relativeCircleApexMarkOfBanding_eq_of_cone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
    {A : X.HomotopyCategory} :
    let S := (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f)
    let XS := sliceAt X S
    let v := overcategoryVertex (arrowVertexEdge ((unbandedGerbesIncl X 1).app (op ⦋0⦌) f))
    ∀ [XS.Quasicategory] [CartesianMonoidalCategory XS.HomotopyCategory]
    (B : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk B.val)]
    {qB : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ XS}
    (hqB : simplicialJoinInr _ _ ≫ qB = coprod.desc (SSet.const v) (SSet.const B.val))
    (hlB : IsLimitDiagram qB)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qB)) v}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qB)) B.val}
    (hp₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qB)
    (hp₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qB)
    (band : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0 v B hqB hlB hp₁ hp₂)
    (proj : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk B.val) ⟶ A),
    ∀ {q : simplicialLeftCone (∂Δ[2] : SSet.{u + 1}) ⟶ XS}
      (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) (hl : IsLimitDiagram q),
    let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let J_v := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ XS))
    let β := J_v.map band.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
    let cone := exists_relativeCircleLimitCone_in_slice hX f
    relativeCircleApexMarkOfBanding hX f B hqB hlB hp₁ hp₂ band proj =
      eqToHom (congrArg HomotopyCategory.mk (relativeCircleApex_eq_of_ambientCone hX f cone.choose_spec.2.1)) ≫
        J.map (limitConeApexIso cone.choose_spec.1 cone.choose_spec.2.2 hq hl).hom ≫
        J.map (apexCoefficientMap band.piData β hq hl) ≫ proj := by
  intro S XS v _ _ B _ qB hqB hlB p₁ p₂ hp₁ hp₂ band proj q hq hl J J_v β cone
  change eqToHom (congrArg HomotopyCategory.mk (relativeCircleApex_eq_of_ambientCone hX f cone.choose_spec.2.1)) ≫
      J.map (apexCoefficientMap band.piData β cone.choose_spec.1 cone.choose_spec.2.2) ≫ proj = _
  rw [← J.map_comp_assoc, limitConeApexIso_comp_apexCoefficientMap]




end

end HigherToposTheory.BandedGerbeFixedBandBridge

end

section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem circleClassifierMarking_iff_inducedSliceEndOfBanding_geometric
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X 1)).edge)) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    let XS := sliceAt X S
    let XY := sliceAt X Y
    let fₛ := unbandedGerbeSliceVertex f
    let gᵧ := unbandedGerbeSliceVertex g
    let gₛ := P.functor.app (op ⦋0⦌) gᵧ
    ∀ [quasiS : XS.Quasicategory] [quasiY : XY.Quasicategory]
        [CartesianMonoidalCategory X.HomotopyCategory]
        [cartS : CartesianMonoidalCategory XS.HomotopyCategory] [cartY : CartesianMonoidalCategory XY.HomotopyCategory]
        {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
        {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
        (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
        (hlS : IsLimitDiagram qS)
        {pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S}
        {rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A}
        (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
        (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
        {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
        (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
        (hlY : IsLimitDiagram qY)
        {pY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) Y}
        {rY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) A}
        (hpY : SSet.yonedaEquiv.symm pY.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
        (hrY : SSet.yonedaEquiv.symm rY.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
        (A_S : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌)
        (hAS : A_S.val = overcategoryVertex pS)
        (A_Y : (truncatedObjects 0 XY : SSet.{u + 1}) _⦋0⦌)
        (hAY : A_Y.val = overcategoryVertex pY),
      letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
      letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlY hpY hrY
      ∀ {qf : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqf : simplicialJoinInr _ _ ≫ qf = coprod.desc (SSet.const fₛ) (SSet.const A_S.val))
        (hlf : IsLimitDiagram qf)
        {pf₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) fₛ}
        {pf₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) A_S.val}
        (hf₁ : SSet.yonedaEquiv.symm pf₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qf)
        (hf₂ : SSet.yonedaEquiv.symm pf₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qf)
        {qg : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XY}
        (hqg : simplicialJoinInr _ _ ≫ qg = coprod.desc (SSet.const gᵧ) (SSet.const A_Y.val))
        (hlg : IsLimitDiagram qg)
        {pg₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) gᵧ}
        {pg₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) A_Y.val}
        (hg₁ : SSet.yonedaEquiv.symm pg₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg)
        (hg₂ : SSet.yonedaEquiv.symm pg₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg)
        {qp : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqp : simplicialJoinInr _ _ ≫ qp = coprod.desc (SSet.const gₛ) (SSet.const A_S.val))
        (hlp : IsLimitDiagram qp)
        {pp₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) gₛ}
        {pp₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) A_S.val}
        (hp₁ : SSet.yonedaEquiv.symm pp₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qp)
        (hp₂ : SSet.yonedaEquiv.symm pp₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qp)
        (bf : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0 fₛ A_S hqf hlf hf₁ hf₂)
        (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0 gᵧ A_Y hqg hlg hg₁ hg₂)
        (φ : GeometricMorphism.{u, u + 1} XS XY) (hφ : φ.inverseImage = P.functor)
        [cart : CartesianMonoidalCategory (sliceAt XS gₛ).HomotopyCategory],
      let p₀ := eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hAS)) ≫
          sliceCoefficientProjection pS rS
      let p₁ := eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫
          sliceCoefficientProjection pY rY
      let μ := @relativeCircleApexMarkOfBanding X _ hX f _ quasiS cartS A_S _ qf hqf hlf pf₁ pf₂ hf₁ hf₂ bf p₀
      let ν := @relativeCircleApexMarkOfBanding X _ hX g _ quasiY cartY A_Y _ qg hqg hlg pg₁ pg₂ hg₁ hg₂ bg p₁
      let bp := gerbeBanding_slicePullback hX P φ hφ hqS hlS hpS hrS hqY hlY hpY hrY
        A_S hAS A_Y hAY gᵧ hqg hlg hg₁ hg₂ bg hqp hlp hp₁ hp₂ (cartSliceGS := cart)
      homMk (s.map (relativeCircleApexMap hX)) ≫ ν = μ ↔
        inducedSliceEndOfBanding φ.sourceTopos A_S hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂ bf bp
          (homMk (gerbeEdgeSliceEdge s P)) = 𝟙 _ := by
  intro S Y XS XY fₛ gᵧ gₛ _ _ _ _ _ A _ qS hqS hlS pS rS hpS hrS qY hqY hlY pY rY hpY hrY
    A_S hAS A_Y hAY qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg φ hφ cart p₀ p₁ μ ν bp
  let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlY hpY hrY
  let a := slicePullbackConstantIso hX P hqS hlS hpS hrS hqY hlY hpY hrY A_S hAS A_Y hAY
  have ha := isMonHom_slicePullbackConstantIso hX P φ hφ hqS hlS hpS hrS hqY hlY hpY hrY A_S hAS A_Y hAY
  have hGeo := circleSliceMarking_comp_iff_inducedSliceEndOfBanding_geometric hX s P A_S A_Y
    hqf hlf hf₁ hf₂ hqg hlg hg₁ hg₂ hqp hlp hp₁ hp₂ bf bg φ hφ a ha (cart := cart)
  let D_f := circleEndpointData hX f
  let D_g := circleEndpointData hX g
  let J_f := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const fₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS))
  let J_g := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const gᵧ : (Δ[0] : SSet.{u + 1}) ⟶ XY))
  let β_f := J_f.map bf.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex pf₁)) ≫ homMk pf₂
  let β_g := J_g.map bg.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex pg₁)) ≫ homMk pg₂
  let a₀ := apexCoefficientMap bf.piData β_f D_f.hq D_f.hlim
  let a₁ := apexCoefficientMap bg.piData β_g D_g.hq D_g.hlim
  let μ₀ := a₀ ≫ eqToHom (congrArg HomotopyCategory.mk hAS)
  let μ₁ := a₁ ≫ eqToHom (congrArg HomotopyCategory.mk hAY)
  have hMark := relativeCircleMarkEquation_iff_slice hX s P hqS hlS hpS hrS pY rY μ₀ μ₁
  let M := SSet.mapHomotopyCategory P.functor
  let ψ := P.factorOverEdge (circle_cotensorOverEdge hX s)
  let k := pullbackConstantSliceMap P pY rY hqS hlS hpS hrS
  have hk : a.hom ≫ eqToHom (congrArg HomotopyCategory.mk hAS) =
      M.map (eqToHom (congrArg HomotopyCategory.mk hAY)) ≫ k := by
    dsimp only [a, slicePullbackConstantIso, Iso.trans_hom, eqToIso.hom]
    rw [eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  have hComp : (ψ ≫ M.map a₁ ≫ a.hom) ≫ eqToHom (congrArg HomotopyCategory.mk hAS) = ψ ≫ M.map μ₁ ≫ k := by
    dsimp only [μ₁]
    rw [Functor.map_comp]
    simp only [Category.assoc, hk]
  have hμ : μ = eqToHom (congrArg HomotopyCategory.mk (relativeCircleApex_eq_of_ambientCone hX f D_f.hamb)) ≫
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S)) μ₀ ≫ sliceCoefficientProjection pS rS := by
    change eqToHom _ ≫ homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S)) a₀ ≫ p₀ = _
    dsimp only [μ₀, p₀]
    rw [homotopyCategoryMap_comp, Category.assoc, homotopyCategoryMap_eqToHom]
    exact hAS
  have hν : ν = eqToHom (congrArg HomotopyCategory.mk (relativeCircleApex_eq_of_ambientCone hX g D_g.hamb)) ≫
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const Y)) μ₁ ≫ sliceCoefficientProjection pY rY := by
    change eqToHom _ ≫ homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const Y)) a₁ ≫ p₁ = _
    dsimp only [μ₁, p₁]
    rw [homotopyCategoryMap_comp, Category.assoc, homotopyCategoryMap_eqToHom]
    exact hAY
  rw [hμ, hν]
  refine hMark.trans ((?_ : ψ ≫ M.map μ₁ ≫ k = μ₀ ↔ ψ ≫ M.map a₁ ≫ a.hom = a₀).trans ?_)
  · rw [← hComp]
    exact cancel_mono _
  · exact hGeo


end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeMappingSpaces
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.RelativeBandFunctor

set_option backward.isDefEq.respectTransparency false in
private theorem isFixedBandComponent_circle_of_ambientRepresentative_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) {A : X.HomotopyCategory}
    (μ : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ A)
    (ν : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) g) ⟶ A) :
    let χ := relativeCircleMarkingClassifier hX
    let a := relativeCircleVertexOfApexMark hX f μ
    let b := relativeCircleVertexOfApexMark hX g ν
    let μ' := eqToHom (relativeCircleMarkingClassifier_obj hX f) ≫ μ
    let ν' := eqToHom (relativeCircleMarkingClassifier_obj hX g) ≫ ν
    let f' := (pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) a
    let g' := (pullback.fst χ (nerveMap (Over.forget A))).app (op ⦋0⦌) b
    let s' : Edge f' g' := s.ofEq (bandedGerbeVertexOfMark_fst χ f μ').symm
      (bandedGerbeVertexOfMark_fst χ g ν').symm
    ∀ c : π₀ (leftMappingSpace f' g'),
      mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X 1) f' g') c =
        (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s'.map (unbandedGerbesIncl X 1))) →
      (isFixedBandComponent 1 χ (Over.forget A) a b c ↔ homMk (s.map (relativeCircleApexMap hX)) ≫ ν = μ) := by
  intro χ a b μ' ν' f' g' s' c hc
  refine (isFixedBandComponent_of_ambientRepresentative_iff hX χ s μ' ν' c hc).trans ?_
  rw [← relativeCircleMarkingClassifier_map_edge]
  dsimp only [μ', ν']
  constructor
  · intro h
    simp only [Category.assoc]
    rw [h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · intro h
    have h' := congrArg (eqToHom (relativeCircleMarkingClassifier_obj hX f) ≫ ·) h
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h'


end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeMappingSpaces
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isFixedBandComponent_relativeCircle_iff_geometric
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (e : Edge ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f)
      ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g))
    (he : s.map (unbandedGerbesTarget X 1) = e)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X 1).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm e.edge))
    (w : HomotopyCategory.mk (unbandedGerbeSliceVertex f) ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g)))
    (hw : HEq (gerbeEdgeSliceMap s (he.symm ▸ P)) w) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    let XS := sliceAt X S
    let XY := sliceAt X Y
    let fₛ := unbandedGerbeSliceVertex f
    let gᵧ := unbandedGerbeSliceVertex g
    let gₛ := P.functor.app (op ⦋0⦌) gᵧ
    ∀ [quasiS : XS.Quasicategory] [quasiY : XY.Quasicategory]
        [CartesianMonoidalCategory X.HomotopyCategory]
        [cartS : CartesianMonoidalCategory XS.HomotopyCategory] [cartY : CartesianMonoidalCategory XY.HomotopyCategory]
        {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
        {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
        (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
        (hlS : IsLimitDiagram qS)
        {pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S}
        {rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A}
        (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
        (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
        {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
        (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
        (hlY : IsLimitDiagram qY)
        {pY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) Y}
        {rY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) A}
        (hpY : SSet.yonedaEquiv.symm pY.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
        (hrY : SSet.yonedaEquiv.symm rY.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
        (A_S : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌)
        (hAS : A_S.val = overcategoryVertex pS)
        (A_Y : (truncatedObjects 0 XY : SSet.{u + 1}) _⦋0⦌)
        (hAY : A_Y.val = overcategoryVertex pY),
      letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
      letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlY hpY hrY
      ∀ {qf : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqf : simplicialJoinInr _ _ ≫ qf = coprod.desc (SSet.const fₛ) (SSet.const A_S.val))
        (hlf : IsLimitDiagram qf)
        {pf₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) fₛ}
        {pf₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) A_S.val}
        (hf₁ : SSet.yonedaEquiv.symm pf₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qf)
        (hf₂ : SSet.yonedaEquiv.symm pf₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qf)
        {qg : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XY}
        (hqg : simplicialJoinInr _ _ ≫ qg = coprod.desc (SSet.const gᵧ) (SSet.const A_Y.val))
        (hlg : IsLimitDiagram qg)
        {pg₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) gᵧ}
        {pg₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) A_Y.val}
        (hg₁ : SSet.yonedaEquiv.symm pg₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg)
        (hg₂ : SSet.yonedaEquiv.symm pg₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg)
        {qp : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqp : simplicialJoinInr _ _ ≫ qp = coprod.desc (SSet.const gₛ) (SSet.const A_S.val))
        (hlp : IsLimitDiagram qp)
        {pp₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) gₛ}
        {pp₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) A_S.val}
        (hp₁ : SSet.yonedaEquiv.symm pp₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qp)
        (hp₂ : SSet.yonedaEquiv.symm pp₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qp)
        (bf : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0 fₛ A_S hqf hlf hf₁ hf₂)
        (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0 gᵧ A_Y hqg hlg hg₁ hg₂)
        (φ : GeometricMorphism.{u, u + 1} XS XY) (hφ : φ.inverseImage = P.functor)
        [cart : CartesianMonoidalCategory (sliceAt XS gₛ).HomotopyCategory],
      let p₀ := eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hAS)) ≫
          sliceCoefficientProjection pS rS
      let p₁ := eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫
          sliceCoefficientProjection pY rY
      let μ := @relativeCircleApexMarkOfBanding X _ hX f _ quasiS cartS A_S _ qf hqf hlf pf₁ pf₂ hf₁ hf₂ bf p₀
      let ν := @relativeCircleApexMarkOfBanding X _ hX g _ quasiY cartY A_Y _ qg hqg hlg pg₁ pg₂ hg₁ hg₂ bg p₁
      let bp := gerbeBanding_slicePullback hX P φ hφ hqS hlS hpS hrS hqY hlY hpY hrY
        A_S hAS A_Y hAY gᵧ hqg hlg hg₁ hg₂ bg hqp hlp hp₁ hp₂ (cartSliceGS := cart)
      let χ := relativeCircleMarkingClassifier hX
      let a := relativeCircleVertexOfApexMark hX f μ
      let b := relativeCircleVertexOfApexMark hX g ν
      let μ' := eqToHom (relativeCircleMarkingClassifier_obj hX f) ≫ μ
      let ν' := eqToHom (relativeCircleMarkingClassifier_obj hX g) ≫ ν
      let f' := (pullback.fst χ (nerveMap (Over.forget (HomotopyCategory.mk A)))).app (op ⦋0⦌) a
      let g' := (pullback.fst χ (nerveMap (Over.forget (HomotopyCategory.mk A)))).app (op ⦋0⦌) b
      let s' : Edge f' g' := s.ofEq (bandedGerbeVertexOfMark_fst χ f μ').symm
        (bandedGerbeVertexOfMark_fst χ g ν').symm
      ∀ d : π₀ (leftMappingSpace f' g'),
        mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X 1) f' g') d =
          (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s'.map (unbandedGerbesIncl X 1))) →
        (isFixedBandComponent 1 χ (Over.forget (HomotopyCategory.mk A)) a b d ↔
          inducedSliceEndOfBanding φ.sourceTopos A_S hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂ bf bp w = 𝟙 _) := by
  subst e
  intro S Y XS XY fₛ gᵧ gₛ _ _ _ _ _ A _ qS hqS hlS pS rS hpS hrS qY hqY hlY pY rY hpY hrY
    A_S hAS A_Y hAY qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg φ hφ cart p₀ p₁ μ ν bp χ a b μ' ν' f' g' s' d hd
  have hw' : homMk (gerbeEdgeSliceEdge s P) = w :=
    (gerbeEdgeSliceEdge_homMk s P).trans (eq_of_heq hw)
  rw [← hw']
  exact (isFixedBandComponent_circle_of_ambientRepresentative_iff hX s μ ν d hd).trans
    (circleClassifierMarking_iff_inducedSliceEndOfBanding_geometric hX s P
      hqS hlS hpS hrS hqY hlY hpY hrY A_S hAS A_Y hAY hqf hlf hf₁ hf₂ hqg hlg hg₁ hg₂
      hqp hlp hp₁ hp₂ bf bg φ hφ (cart := cart))


end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeIdentityEquivalence
open HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.UndercategoryMappingFiber
open HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeMappingSpaces
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeCircleClassifier_bridge_compatibility
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g
    ∀ (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
      (hu : unbandedGerbeSliceVertex f = SSet.yonedaEquiv (targetPoint ≫ α))
      (hf : (unbandedGerbesIncl X 1).app (op ⦋0⦌) f =
        SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
      (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)),
    let XS := sliceAt X S
    let XY := sliceAt X Y
    let fₛ := unbandedGerbeSliceVertex f
    let gᵧ := unbandedGerbeSliceVertex g
    let gₛ := P.functor.app (op ⦋0⦌) gᵧ
    ∀ [quasiS : XS.Quasicategory] [quasiY : XY.Quasicategory]
        [CartesianMonoidalCategory X.HomotopyCategory]
        [cartS : CartesianMonoidalCategory XS.HomotopyCategory] [cartY : CartesianMonoidalCategory XY.HomotopyCategory]
        {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
        {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
        (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
        (hlS : IsLimitDiagram qS)
        {pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S}
        {rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A}
        (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
        (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
        {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
        (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
        (hlY : IsLimitDiagram qY)
        {pY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) Y}
        {rY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) A}
        (hpY : SSet.yonedaEquiv.symm pY.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
        (hrY : SSet.yonedaEquiv.symm rY.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
        (A_S : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌)
        (hAS : A_S.val = overcategoryVertex pS)
        (A_Y : (truncatedObjects 0 XY : SSet.{u + 1}) _⦋0⦌)
        (hAY : A_Y.val = overcategoryVertex pY),
      letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
      letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlY hpY hrY
      ∀ {qf : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqf : simplicialJoinInr _ _ ≫ qf = coprod.desc (SSet.const fₛ) (SSet.const A_S.val))
        (hlf : IsLimitDiagram qf)
        {pf₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) fₛ}
        {pf₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) A_S.val}
        (hf₁ : SSet.yonedaEquiv.symm pf₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qf)
        (hf₂ : SSet.yonedaEquiv.symm pf₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qf)
        {qg : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XY}
        (hqg : simplicialJoinInr _ _ ≫ qg = coprod.desc (SSet.const gᵧ) (SSet.const A_Y.val))
        (hlg : IsLimitDiagram qg)
        {pg₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) gᵧ}
        {pg₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) A_Y.val}
        (hg₁ : SSet.yonedaEquiv.symm pg₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg)
        (hg₂ : SSet.yonedaEquiv.symm pg₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg)
        {qp : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqp : simplicialJoinInr _ _ ≫ qp = coprod.desc (SSet.const gₛ) (SSet.const A_S.val))
        (hlp : IsLimitDiagram qp)
        {pp₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) gₛ}
        {pp₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) A_S.val}
        (hp₁ : SSet.yonedaEquiv.symm pp₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qp)
        (hp₂ : SSet.yonedaEquiv.symm pp₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qp)
        (bf : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0 fₛ A_S hqf hlf hf₁ hf₂)
        (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0 gᵧ A_Y hqg hlg hg₁ hg₂)
        (φ : GeometricMorphism.{u, u + 1} XS XY) (hφ : φ.inverseImage = P.functor)
        [cart : CartesianMonoidalCategory (sliceAt XS gₛ).HomotopyCategory],
      let p₀ := eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hAS)) ≫
          sliceCoefficientProjection pS rS
      let p₁ := eqToHom (congrArg HomotopyCategory.mk (congrArg
        ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫
          sliceCoefficientProjection pY rY
      let μ := @relativeCircleApexMarkOfBanding X _ hX f _ quasiS cartS A_S _ qf hqf hlf pf₁ pf₂ hf₁ hf₂ bf p₀
      let ν := @relativeCircleApexMarkOfBanding X _ hX g _ quasiY cartY A_Y _ qg hqg hlg pg₁ pg₂ hg₁ hg₂ bg p₁
      let bp := gerbeBanding_slicePullback hX P φ hφ hqS hlS hpS hrS hqY hlY hpY hrY
        A_S hAS A_Y hAY gᵧ hqg hlg hg₁ hg₂ bg hqp hlp hp₁ hp₂ (cartSliceGS := cart)
      let χ := relativeCircleMarkingClassifier hX
      let a := relativeCircleVertexOfApexMark hX f μ
      let b_vertex := relativeCircleVertexOfApexMark hX g ν
      let μ' := eqToHom (relativeCircleMarkingClassifier_obj hX f) ≫ μ
      let ν' := eqToHom (relativeCircleMarkingClassifier_obj hX g) ≫ ν
      let f' := (pullback.fst χ (nerveMap (Over.forget (HomotopyCategory.mk A)))).app (op ⦋0⦌) a
      let g' := (pullback.fst χ (nerveMap (Over.forget (HomotopyCategory.mk A)))).app (op ⦋0⦌) b_vertex
      ∀ (k : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶ HomotopyCategory.mk gₛ)
        (hk : IsIso k),
      let hf' := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
        (bandedGerbeVertexOfMark_fst χ f μ')).trans hf
      let hg' := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
        (bandedGerbeVertexOfMark_fst χ g ν')).trans (overcategoryArrow_unbandedGerbeSliceVertex g).symm
      let d := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX 1
        α gᵧ b P f' g' hf' hg' k hk).choose
      isFixedBandComponent 1 χ (Over.forget (HomotopyCategory.mk A)) a b_vertex d ↔
        inducedSliceEndOfBanding φ.sourceTopos A_S hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂ bf bp
          (eqToHom (congrArg HomotopyCategory.mk hu) ≫ k) = 𝟙 _ := by
  intro S Y α hu hf b P XS XY fₛ gᵧ gₛ _ _ _ _ _ A _ qS hqS hlS pS rS hpS hrS qY hqY hlY pY rY hpY hrY
    A_S hAS A_Y hAY qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg φ hφ cart p₀ p₁ μ ν bp χ a b_vertex μ' ν' f' g' k hk hf' hg' d
  let J := unbandedGerbesIncl X 1
  let hg := (overcategoryArrow_unbandedGerbeSliceVertex g).symm
  let hfd := bandedGerbeVertexOfMark_fst χ f μ'
  let hgd := bandedGerbeVertexOfMark_fst χ g ν'
  obtain ⟨s, he, hw, hs⟩ := exists_gerbeEdge_representing_postcompCartSquare hX f g α hu hf hg b P k hk
  have hAmbient : mapπ₀ (leftMappingSpaceMap J f' g') d =
      (leftMappingSpaceComponentsEquiv _ _).symm (homMk ((s.ofEq hfd.symm hgd.symm).map J)) := by
    have hClass := (existsUnique_unbandedGerbesComponent_postcompCartSquare_of_isIso hX 1
      α gᵧ b P f' g' hf' hg' k hk).choose_spec.1
    refine hClass.trans (congrArg (leftMappingSpaceComponentsEquiv _ _).symm ?_)
    have hEdge : (s.ofEq hfd.symm hgd.symm).map J =
        (s.map J).ofEq (congrArg (J.app (op ⦋0⦌) ·) hfd.symm) (congrArg (J.app (op ⦋0⦌) ·) hgd.symm) :=
      Edge.ext rfl
    rw [hEdge, homMk_ofEq_aux, hs]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  exact isFixedBandComponent_relativeCircle_iff_geometric hX s (fiberTargetEdgeOfVertex b) he P
    (eqToHom (congrArg HomotopyCategory.mk hu) ≫ k) hw
    hqS hlS hpS hrS hqY hlY hpY hrY A_S hAS A_Y hAY hqf hlf hf₁ hf₂ hqg hlg hg₁ hg₂
    hqp hlp hp₁ hp₂ bf bg φ hφ (cart := cart) d hAmbient


end HigherToposTheory.RelativeBandFunctor

end

/-! ## The fixed-band mapping space in degree one -/

section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeIdentityEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeBandFunctor

set_option autoImplicit false in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem canonicalCircleFixedBandMappingSpaceComparison
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (f₀ g₀ : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f₀
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    ∀ [cartS : CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
      [cartY : CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
      [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
      [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu : unbandedGerbeSliceVertex f₀ = SSet.yonedaEquiv (targetPoint ≫ α))
    (hf : (unbandedGerbesIncl X 1).app (op ⦋0⦌) f₀ = SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos 0 (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_pointedSliceFibreFunctor πS.sourceTopos α hα₀ Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    have hu_α : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ α)) :=
      hu ▸ isGerbe_unbandedGerbeSliceVertex hX f₀
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos 0 ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    have hqK' : simplicialJoinInr _ _ ≫ qKS =
        coprod.desc (SSet.const (unbandedGerbeSliceVertex f₀)) (SSet.const A_S.val) := by
      rw [hu]; exact hqKS
    letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
    let bK := bandK_S.castBase hu.symm hqK'
    let p₀ := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hAS)) ≫ sliceCoefficientProjection πS₁ πS₂
    let p₁ := eqToHom (congrArg HomotopyCategory.mk (congrArg
      ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫ sliceCoefficientProjection πY₁ πY₂
    let μ := @relativeCircleApexMarkOfBanding X _ hX f₀ _ (quasicategory_simplicialOvercategory _) cartS
      A_S _ qKS hqK' hlimKS (πKS₁.ofEq rfl hu.symm) πKS₂ (by exact hKS₁) hKS₂ bK p₀
    let ν := @relativeCircleApexMarkOfBanding X _ hX g₀ _ (quasicategory_simplicialOvercategory _) cartY
      A_Y _ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg p₁
    let χ := relativeCircleMarkingClassifier hX
    let f_A := relativeCircleVertexOfApexMark hX f₀ μ
    let g_A := relativeCircleVertexOfApexMark hX g₀ ν
    let hf_A := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
      (bandedGerbeVertexOfMark_fst χ f₀ (eqToHom (relativeCircleMarkingClassifier_obj hX f₀) ≫ μ))).trans hf
    let hg_A := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
      (bandedGerbeVertexOfMark_fst χ g₀ (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν))).trans (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
      fun c ↦ isBandedPullbackSquareComponent 1 χ (Over.forget (HomotopyCategory.mk A.val))
        f_A g_A (mapπ₀ q_arr c)
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX 1 χ (Over.forget (HomotopyCategory.mk A.val))
        f_A g_A q_arr) ∧
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e := by
  intro S Y g_slice _ _ _ _ πS adjS A A_comm U_A_iso qS hqS hlimS πS₁ πS₂ hS₁ hS₂ qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_S hAS A_Y hAY α hα₀ hu hf qKS hqKS hlimKS πKS₁ πKS₂ hKS₁ hKS₂ piK_S Pα iso_α hiso_α qgY hqgY hlimgY
    πgY₁ πgY₂ hgY₁ hgY₂ bandg hu_α ht_α bandK_S hqK' bK p₀ p₁ μ ν χ f_A g_A hf_A hg_A
    g q_arr Q_arr P_banded
  have hg : IsGerbe 1 g_slice := isGerbe_unbandedGerbeSliceVertex hX g₀
  refine exists_fixedBandMappingSpaceEquiv_lemma_7_2_2_25 hX 0 πS adjS A A_comm U_A_iso
    hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α hqKS hlimKS hKS₁ hKS₂ piK_S Pα iso_α
    hiso_α g_slice hg hqgY hlimgY hgY₁ hgY₂ bandg (HomotopyCategory.mk A.val) χ f_A g_A hf_A hg_A ?_
  intro _ bandActual _ _ b d k hk c_u
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk A.val) := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
  have hMark := relativeCircleClassifier_bridge_compatibility hX f₀ g₀ α hu hf b d.pullback (A := A.val)
    hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY hqK' hlimKS
    (pf₁ := πKS₁.ofEq rfl hu.symm) (by exact hKS₁) hKS₂ hqgY hlimgY hgY₁ hgY₂ d.cone_base d.cone_limit
    d.firstLeg_eq d.secondLeg_eq bK bandg d.geometricMorphism d.inverseImage_eq
    (cart := d.cartesianMonoidal) k hk
  exact hMark.trans (inducedSliceEndOfBanding_castSource_iff d.geometricMorphism.sourceTopos hu.symm A_S
    hqKS hqK' hlimKS hKS₁ hKS₂ d.cone_base d.cone_limit d.firstLeg_eq d.secondLeg_eq bandActual _ k)


end HigherToposTheory.RelativeBandFunctor

end

section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.BandedGerbeIdentityEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeBandFunctor

set_option autoImplicit false in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The marked degree-one gerbe mapping space for the prescribed abelian
coefficient is equivalent to the mapping space from the source base to the
target total object. The ambient comparison selects identity-band components. -/
theorem exists_relativeCircleMappingSpaceComparison
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (f₀ g₀ : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌) :
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f₀
    let Y := (unbandedGerbesTarget X 1).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    ∀ [cartS : CartesianMonoidalCategory (sliceAt X S).HomotopyCategory]
      [cartY : CartesianMonoidalCategory (sliceAt X Y).HomotopyCategory]
      [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
      [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu : unbandedGerbeSliceVertex f₀ = SSet.yonedaEquiv (targetPoint ≫ α))
    (_hf : (unbandedGerbesIncl X 1).app (op ⦋0⦌) f₀ = SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos 0 (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S) Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) 0
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    have hu_α : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ α)) :=
      hu ▸ isGerbe_unbandedGerbeSliceVertex hX f₀
    let ht_α : IsFinal (sliceAt X S)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos 0 ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    let χ := relativeCircleMarkingClassifier hX
    ∃ (f_A g_A : (relativeCircleMarks hX (HomotopyCategory.mk A.val)) _⦋0⦌)
      (hf_A : (bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))).app (op ⦋0⦌) f_A =
        SSet.yonedaEquiv (targetPoint ≫ sectionArrow α))
      (hg_A : (bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))).app (op ⦋0⦌) g_A =
        (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice),
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let q_arr : arrowMappingAmbient α g ⟶
        leftMappingSpace
          ((bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))).app (op ⦋0⦌) f_A)
          ((bandedGerbesIncl 1 χ (Over.forget (HomotopyCategory.mk A.val))).app (op ⦋0⦌) g_A) :=
      arrowMappingAmbientToLeftMapping α g ≫
        (eqToIso (congrArg₂ leftMappingSpace hf_A.symm hg_A.symm)).hom
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let P_banded : π₀ (arrowMappingAmbient α g) → Prop :=
      fun c ↦ isBandedPullbackSquareComponent 1 χ (Over.forget (HomotopyCategory.mk A.val))
        f_A g_A (mapπ₀ q_arr c)
    (∀ c, P_banded c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c) ∧
    HasSimplicialHomotopyInverse
      (bandedGerbesMappingSummandComparison hX 1 χ (Over.forget (HomotopyCategory.mk A.val))
        f_A g_A q_arr) ∧
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P_banded).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e := by
  intro S Y g_slice cartS cartY _ _ πS adjS A A_comm U_A_iso qS hqS hlimS πS₁ πS₂ hS₁ hS₂ qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_S hAS A_Y hAY α hα₀ hu hf qKS hqKS hlimKS πKS₁ πKS₂ hKS₁ hKS₂ piK_S Pα iso_α hiso_α qgY hqgY hlimgY
    πgY₁ πgY₂ hgY₁ hgY₂ bandg hu_α ht_α bandK_S χ
  have h := canonicalCircleFixedBandMappingSpaceComparison hX f₀ g₀ πS adjS A A_comm U_A_iso
    hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf
    hqKS hlimKS hKS₁ hKS₂ piK_S Pα iso_α hiso_α hqgY hlimgY hgY₁ hgY₂ bandg
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk A.val) := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
  have hqK' : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (unbandedGerbeSliceVertex f₀)) (SSet.const A_S.val) := by
    rw [hu]
    exact hqKS
  let bK := bandK_S.castBase hu.symm hqK'
  let p₀ := eqToHom (congrArg HomotopyCategory.mk (congrArg
    ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hAS)) ≫ sliceCoefficientProjection πS₁ πS₂
  let p₁ := eqToHom (congrArg HomotopyCategory.mk (congrArg
    ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌)) hAY)) ≫ sliceCoefficientProjection πY₁ πY₂
  let μ := @relativeCircleApexMarkOfBanding X _ hX f₀ _ (quasicategory_simplicialOvercategory _) cartS
    A_S _ qKS hqK' hlimKS (πKS₁.ofEq rfl hu.symm) πKS₂ (by exact hKS₁) hKS₂ bK p₀
  let ν := @relativeCircleApexMarkOfBanding X _ hX g₀ _ (quasicategory_simplicialOvercategory _) cartY
    A_Y _ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg p₁
  let f_A := relativeCircleVertexOfApexMark hX f₀ μ
  let g_A := relativeCircleVertexOfApexMark hX g₀ ν
  let hf_A := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
    (bandedGerbeVertexOfMark_fst χ f₀ (eqToHom (relativeCircleMarkingClassifier_obj hX f₀) ≫ μ))).trans hf
  let hg_A := (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·)
    (bandedGerbeVertexOfMark_fst χ g₀ (eqToHom (relativeCircleMarkingClassifier_obj hX g₀) ≫ ν))).trans
      (overcategoryArrow_unbandedGerbeSliceVertex g₀).symm
  exact ⟨f_A, g_A, hf_A, hg_A, h⟩

end HigherToposTheory.RelativeBandFunctor

end
