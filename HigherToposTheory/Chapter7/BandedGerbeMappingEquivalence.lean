module

public import HigherToposTheory.Chapter5.UndercategoryMappingFiber
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
public import HigherToposTheory.Chapter7.GerbeCohomologyClassification
public import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.CartesianBoundaryLifting
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.FiberInitialSubcomplex
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import HigherToposTheory.Chapter2.RightFibrationSimplexFiber
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter4.CofinalPushouts
-- `import all` is used solely to unfold `fatUndercategoryPointHomEquiv`,
-- `simplicialUndercategoryIdVertex`, `leftMappingSpaceComponentsEquiv`, and
-- `compositionSummandOfHomPred`.
import all HigherToposTheory.Chapter4.FatUndercategory
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.QuillenTheoremA
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.RelativeInitialProductBoundary
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Arrow-slice mapping diagram, strict fibers, and base change for HTT Lemma 7.2.2.25

This module formalizes the simplicial arrow-slice diagram, trivial Kan fibrations, strict fiber
comparisons with `UndercategoryMappingFiber`, and slice base change for
[HTT Lemma 7.2.2.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=751)
(April 9, 2017 IAS edition, printed pp. 733–734 / PDF pp. 751–752), preserving the 3-way
`Z' / unbanded / Z''` distinction of Hub `#3662` and reusing the fiberwise comparison machinery of
`HigherToposTheory.Chapter7.GerbeCohomologyClassification`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse arrowEndpoint arrowVertexOfEdge
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one
    boundaryFirstVertex componentSubcomplex componentSubcomplexMap
    componentSubcomplexMap_ι componentSubcomplex_kanComplex
    fixedSourceArrows fixedSourceArrowsInclusion
    fixedSourceArrowsHomEquiv fixedSourceArrowsHomEquiv_uncurry
    hasSimplicialHomotopyInverse_componentSubcomplexMap
    hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap
    hasSimplicialHomotopyInverse_of_iso_square
    isIso_toKanHomotopyCategory_map_iff_of_kan
    kanComplex_pullback_of_rightFibrations kanComplex_standardPoint
    lastOuterHornFinalEdge leftMappingSpace leftMappingSpaceMap
    leftMappingSpace_kanComplex prefixPointJoinBaseToHorn
    prefixPointJoinBaseToHorn_ι prefixPointJoinHornToHorn
    prefixPointJoinHornToHorn_ι prefixPointJoinHorn_isPushout
    prefixPointJoinStdIso prefixPointJoinStdIso_base
    rlp_monomorphisms_of_fibration_of_trivial_vertexFibers
    stdSimplex_hom_ext_on_vertices toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.BandedGerbeMappingEquivalence

noncomputable section

/-! ## Section 1: Component summands, arrow evaluations, and the simplicial diagram of Lemma 7.2.2.25 -/

section SimplicialDiagram

/-- Every union of connected components `componentSubcomplex P` satisfies
`GerbeCohomologyClassification.IsComponentSummand`. -/
theorem isComponentSummand_componentSubcomplex {Z : SSet.{u}} (P : π₀ Z → Prop) :
    IsComponentSummand (componentSubcomplex P) where
  mem_of_vertex {n} σ v hv := by
    intro u
    have hconst : π₀.mk (Z.map u.op σ) = π₀.mk (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op σ) := by
      let i₀ : Fin (n + 1) := u.toOrderHom 0
      have hu : u = SimplexCategory.const ⦋0⦌ ⦋n⦌ i₀ := by
        apply SimplexCategory.Hom.ext
        ext j
        fin_cases j
        rfl
      rw [hu]
      rcases le_total i₀ v with hle | hle
      · let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
          { toFun := fun k ↦ if k = 0 then i₀ else v
            monotone' := fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all }
        refine π₀.sound (Edge.mk (Z.map e.op σ) ?_ ?_)
        · change Z.map (SimplexCategory.δ 1).op (Z.map e.op σ) = _
          rw [← ConcreteCategory.comp_apply, ← Z.map_comp, ← op_comp]
          exact congrArg (fun k : ⦋0⦌ ⟶ ⦋n⦌ ↦ Z.map k.op σ)
            (by apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl)
        · change Z.map (SimplexCategory.δ 0).op (Z.map e.op σ) = _
          rw [← ConcreteCategory.comp_apply, ← Z.map_comp, ← op_comp]
          exact congrArg (fun k : ⦋0⦌ ⟶ ⦋n⦌ ↦ Z.map k.op σ)
            (by apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl)
      · let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
          { toFun := fun k ↦ if k = 0 then v else i₀
            monotone' := fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all }
        refine (π₀.sound (Edge.mk (Z.map e.op σ) ?_ ?_)).symm
        · change Z.map (SimplexCategory.δ 1).op (Z.map e.op σ) = _
          rw [← ConcreteCategory.comp_apply, ← Z.map_comp, ← op_comp]
          exact congrArg (fun k : ⦋0⦌ ⟶ ⦋n⦌ ↦ Z.map k.op σ)
            (by apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl)
        · change Z.map (SimplexCategory.δ 0).op (Z.map e.op σ) = _
          rw [← ConcreteCategory.comp_apply, ← Z.map_comp, ← op_comp]
          exact congrArg (fun k : ⦋0⦌ ⟶ ⦋n⦌ ↦ Z.map k.op σ)
            (by apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl)
    have hv' : P (π₀.mk (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op σ)) := by
      have := hv (𝟙 ⦋0⦌)
      rwa [op_id, Z.map_id, ConcreteCategory.id_apply] at this
    rwa [hconst]

/-- Source evaluation `Fun(Δ¹, C) ⟶ C` on the arrow simplicial set of an `∞`-category `C` is a
Cartesian fibration (HTT Corollary 2.4.7.12). -/
theorem isCartesianFibration_arrowEndpoint_zero (C : SSet.{u}) [C.Quasicategory] :
    IsCartesianFibration (arrowEndpoint C 0) := by
  have h := (isBifibration_arrowEndpoint C).isCartesianFibration_snd
  rwa [CartesianMonoidalCategory.lift_snd] at h

/-- Target evaluation `overcategoryArrow (SSet.const S) ≫ arrowEndpoint C 1` is constant at `S`. -/
@[reassoc]
theorem overcategoryArrow_arrowEndpoint_one {C : SSet.{u}} (S : C _⦋0⦌) :
    overcategoryArrow (SSet.const S) ≫ arrowEndpoint C 1 = SSet.const S := by
  rw [overcategoryArrow, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

/-- Applying `overcategoryArrow (SSet.const S)` to the identity vertex `id_S` in `C_{/S}` yields
`arrowVertexOfEdge (Edge.id S)` in `Fun(Δ¹, C)`. -/
theorem overcategoryArrow_app_id {C : SSet.{u}} (S : C _⦋0⦌) :
    (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex (Edge.id S)) =
      arrowVertexOfEdge (Edge.id S) := by
  let v := (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex (Edge.id S))
  have h1 : (arrowVertexEdge v).edge = (Edge.id S).edge :=
    (arrowVertexEdge_overcategoryArrow _).trans (overVertexEdgeStruct_overcategoryVertex _)
  have h2 : arrowVertexOfEdge (arrowVertexEdge v) = v := by
    rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq, arrowVertexEdge_edge_eq,
      Equiv.symm_apply_apply]
    dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [curry'_uncurry', Equiv.apply_symm_apply]
  have h3 : arrowVertexOfEdge (arrowVertexEdge v) = arrowVertexOfEdge (Edge.id S) := by
    rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq,
      LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq, h1]
  exact h2.symm.trans h3

/-- Pulling back `simplicialUndercategoryRelativeComparison (initial.to K) p q` along a vertex
`x : Δ[0] ⟶ C` identifies the strict-fiber postcomposition map with a base change of the relative
undercategory comparison. -/
private theorem isLeftFibration_simplicialUndercategoryFiberChange_id
    {K C D : SSet.{u}} (p : K ⟶ C) {r : K ⟶ D} (q : C ⟶ D) [SSet.InnerFibration q]
    (h : 𝟙 K ≫ p ≫ q = r) (x : (Δ[0] : SSet.{u}) ⟶ C) {y : (Δ[0] : SSet.{u}) ⟶ D} (hy : x ≫ q = y) :
    IsLeftFibration (simplicialUndercategoryFiberChange p (𝟙 K) q h x hy) := by
  have hr : p ≫ q = r := by simpa only [Category.id_comp] using h
  subst hr
  let bot : SSet.{u} := (⊥ : K.Subcomplex)
  let i : bot ⟶ K := (⊥ : K.Subcomplex).ι
  have hbot : IsInitial bot :=
    IsInitial.ofUniqueHom
      (fun Y ↦ { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.2
                 naturality := fun _ _ _ ↦ by ext x; exact False.elim x.2 })
      (fun _ _ ↦ by ext _ x; exact False.elim x.2)
  let : IsIso (simplicialUndercategoryProjection (i ≫ p)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial hbot (i ≫ p)
  let : IsIso (simplicialUndercategoryProjection (i ≫ p ≫ q)) :=
    isIso_simplicialUndercategoryProjection_of_isInitial hbot (i ≫ p ≫ q)
  let eC : simplicialUndercategory (i ≫ p) ≅ C :=
    asIso (simplicialUndercategoryProjection (i ≫ p))
  let eD : simplicialUndercategory (i ≫ p ≫ q) ≅ D :=
    asIso (simplicialUndercategoryProjection (i ≫ p ≫ q))
  let eR : relativeSimplicialUndercategory i p q ≅
      pullback q (simplicialUndercategoryProjection (p ≫ q)) :=
    asIso (pullback.map _ _ q (simplicialUndercategoryProjection (p ≫ q)) eC.hom (𝟙 _) eD.hom
      (simplicialUndercategoryChange_projection (i ≫ p) (𝟙 _) q (by simp))
      (by
        rw [Category.id_comp]
        exact simplicialUndercategoryChange_projection (p ≫ q) i (𝟙 D) (by simp)))
  let compRel : simplicialUndercategory p ⟶ pullback q (simplicialUndercategoryProjection (p ≫ q)) :=
    simplicialUndercategoryRelativeComparison i p q ≫ eR.hom
  have hcompRel_fst : compRel ≫ pullback.fst _ _ = simplicialUndercategoryProjection p := by
    dsimp only [compRel, eR]
    rw [Category.assoc, asIso_hom, pullback.map, pullback.lift_fst,
      simplicialUndercategoryRelativeComparison_fst_assoc]
    exact simplicialUndercategoryChange_projection p i (𝟙 C) (by simp)
  have hcompRel_snd : compRel ≫ pullback.snd _ _ =
      simplicialUndercategoryChange (r := p ≫ q) p (𝟙 K) q (Category.id_comp _) := by
    dsimp only [compRel, eR]
    rw [Category.assoc, asIso_hom, pullback.map, pullback.lift_snd, Category.comp_id,
      simplicialUndercategoryRelativeComparison_snd]
  have hL_compRel : IsLeftFibration compRel := by
    intro n j hj
    have hL := isLeftFibration_simplicialUndercategoryRelativeComparison i p q n j hj
    exact (HasLiftingProperty.iff_of_arrow_iso_right _
      (CategoryTheory.Arrow.isoMk
        (f := CategoryTheory.Arrow.mk (simplicialUndercategoryRelativeComparison i p q))
        (g := CategoryTheory.Arrow.mk compRel)
        (Iso.refl _) eR (Category.id_comp _))).1 hL
  let g : simplicialUndercategoryFiber (p ≫ q) y ⟶
      pullback q (simplicialUndercategoryProjection (p ≫ q)) :=
    pullback.lift (pullback.snd _ _ ≫ x) (pullback.fst _ _)
      (by rw [Category.assoc, hy, ← pullback.condition])
  have hpb : IsPullback (pullback.fst (simplicialUndercategoryProjection p) x)
      (simplicialUndercategoryFiberChange p (𝟙 K) q h x hy) compRel g := by
    have hcomm : pullback.fst (simplicialUndercategoryProjection p) x ≫ compRel =
        simplicialUndercategoryFiberChange p (𝟙 K) q h x hy ≫ g := by
      apply pullback.hom_ext
      · rw [Category.assoc, hcompRel_fst, Category.assoc, pullback.lift_fst,
          simplicialUndercategoryFiberChange_snd_assoc, pullback.condition]
      · rw [Category.assoc, hcompRel_snd, Category.assoc, pullback.lift_snd,
          simplicialUndercategoryFiberChange_fst]
    refine IsPullback.of_isLimit' ⟨hcomm⟩ (PullbackCone.IsLimit.mk hcomm
      (fun s ↦ pullback.lift s.fst (s.snd ≫ pullback.snd _ _) ?_)
      (fun s ↦ pullback.lift_fst _ _ _)
      (fun s ↦ ?_)
      (fun s m hm₁ hm₂ ↦ ?_))
    · have h1 := congrArg (· ≫ pullback.fst q (simplicialUndercategoryProjection (p ≫ q))) s.condition
      simpa only [Category.assoc, hcompRel_fst, g, pullback.lift_fst] using h1
    · apply pullback.hom_ext
      · rw [Category.assoc, simplicialUndercategoryFiberChange_fst, pullback.lift_fst_assoc]
        have h2 := congrArg (· ≫ pullback.snd q (simplicialUndercategoryProjection (p ≫ q))) s.condition
        simpa only [Category.assoc, hcompRel_snd, g, pullback.lift_snd] using h2
      · rw [Category.assoc, simplicialUndercategoryFiberChange_snd, pullback.lift_snd]
    · apply pullback.hom_ext
      · rw [hm₁, pullback.lift_fst]
      · rw [pullback.lift_snd, ← hm₂, Category.assoc, simplicialUndercategoryFiberChange_snd]
  intro n j hj
  let : HasLiftingProperty (horn (n + 1) j).ι compRel := hL_compRel n j hj
  exact hpb.hasLiftingProperty (horn (n + 1) j).ι

/-- Postcomposition of strict undercategory fibers along any inner fibration into a quasicategory
is a Kan fibration. -/
theorem fibration_simplicialUndercategoryFiberChange_id
    {K C D : SSet.{u}} [D.Quasicategory] (p : K ⟶ C) {r : K ⟶ D} (q : C ⟶ D) [SSet.InnerFibration q]
    (h : 𝟙 K ≫ p ≫ q = r) (x : (Δ[0] : SSet.{u}) ⟶ C) {y : (Δ[0] : SSet.{u}) ⟶ D} (hy : x ≫ q = y) :
    Fibration (simplicialUndercategoryFiberChange p (𝟙 K) q h x hy) := by
  let : (simplicialUndercategoryFiber r y).KanComplex :=
    kanComplex_simplicialUndercategoryFiber r y
  exact fibration_of_isLeftFibration_of_kanComplex _
    (isLeftFibration_simplicialUndercategoryFiberChange_id p q h x hy)

private theorem trivialKanFibrations_idArrowPrecomposition {C : SSet.{u}} [C.Quasicategory]
    (S : C _⦋0⦌) (y : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (precompositionMap (SSet.const S : ArrowShape.{u} ⟶ C) y) := by
  let f : ArrowShape.{u} ⟶ C := SSet.const S
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  let : Fibration (precompositionMap f y) := fibration_precompositionMap f y
  refine rlp_monomorphisms_of_fibration_of_trivial_vertexFibers (precompositionMap f y) fun v ↦ ?_
  obtain ⟨g, hg, hy, rfl⟩ := exists_eq_originalPoint f y v
  subst hy
  rw [eqToHom_refl, Category.comp_id]
  let e : PrecompositionFiber f g hg ≅
      leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g hg) :=
    precompositionFiberIso f g hg
  rw [show terminal.from (PrecompositionFiber f g hg) =
      e.hom ≫ terminal.from (leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g hg))
      from terminal.hom_ext _ _]
  refine (monomorphisms SSet.{u}).rlp.comp_mem _ _ (MorphismProperty.of_isIso _ _) ?_
  have hs : sourcePoint ≫ f = SSet.const S := SSet.comp_const _ _
  have hEq : sliceArrow f f rfl =
      (eqToIso (congrArg simplicialUndercategory hs.symm)).hom.app (op ⦋0⦌)
        (simplicialUndercategoryIdVertex S) := by
    have key : ∀ (p : (Δ[0] : SSet.{u}) ⟶ C) (hp : p = SSet.const S)
        (hpf : sourcePoint ≫ f = p),
        (simplicialUndercategoryVertexEquiv p).symm ⟨f, hpf⟩ =
          (eqToIso (congrArg simplicialUndercategory hp.symm)).hom.app (op ⦋0⦌)
            (simplicialUndercategoryIdVertex S) := by
      rintro _ rfl hpf
      apply (simplicialUndercategoryVertexEquiv (SSet.const S)).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply]
      change f = (simplicialUndercategoryVertexEquiv (SSet.const S)
        (simplicialUndercategoryIdVertex S)).val
      rw [simplicialUndercategoryIdVertex, Equiv.apply_symm_apply]
    exact key (sourcePoint ≫ f) hs rfl
  have hInit : LeanFormalizations.Quasicategories.IsInitial
      (simplicialUndercategory (sourcePoint ≫ f)) (sliceArrow f f rfl) := by
    rw [hEq]
    let eU := eqToIso (congrArg simplicialUndercategory hs.symm)
    let : (simplicialUndercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialUndercategory _
    let : (simplicialUndercategory (sourcePoint ≫ f)).Quasicategory :=
      quasicategory_simplicialUndercategory _
    exact (HigherToposTheory.ZeroToposDisjointCoproducts.isInitial_iff_of_categoricalEquivalences
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences eU.hom).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eU.hom))
      (simplicialUndercategoryIdVertex S)).1 (isInitial_simplicialUndercategoryIdVertex S)
  let : (simplicialUndercategory (sourcePoint ≫ f)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hProj : trivialKanFibrations
      (simplicialUndercategoryProjection (SSet.const (sliceArrow f f rfl) : (Δ[0] : SSet.{u}) ⟶ _)) :=
    (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection (sliceArrow f f rfl)).1 hInit
  have hFibTriv := hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations hProj
    (SSet.const (sliceArrow f g hg))
  let eFib := simplicialUndercategoryPointFiberIsoLeftMappingSpace (sliceArrow f f rfl) (sliceArrow f g hg)
  let : (simplicialUndercategoryFiber (SSet.const (sliceArrow f f rfl) : (Δ[0] : SSet.{u}) ⟶ _)
      (SSet.const (sliceArrow f g hg))).KanComplex :=
    kanComplex_simplicialUndercategoryFiber
      (SSet.const (sliceArrow f f rfl) : (Δ[0] : SSet.{u}) ⟶ _) (SSet.const (sliceArrow f g hg))
  have hTrivFib := (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).2 hFibTriv
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTrivFib
  rw [show terminal.from (leftMappingSpace (sliceArrow f f rfl) (sliceArrow f g hg)) =
      eFib.inv ≫ terminal.from _ from terminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (MorphismProperty.of_isIso _ _) hTrivFib

/-- Restriction `X_{id_S/} ×_X {Y} ⟶ X_{S/} ×_X {Y}` from the degenerate arrow `id_S` to its source
vertex `S` is a trivial Kan fibration in every quasicategory `C` (HTT Lemma 7.2.2.25, p. 734). -/
theorem trivialKanFibrations_idArrowRestriction {C : SSet.{u}} [C.Quasicategory]
    (S Y : C _⦋0⦌) :
    trivialKanFibrations (simplicialUndercategoryFiberRestrict
      (SSet.const S : ArrowShape.{u} ⟶ C) sourcePoint (SSet.const Y)) := by
  let f : ArrowShape.{u} ⟶ C := SSet.const S
  let y : (Δ[0] : SSet.{u}) ⟶ C := SSet.const Y
  have he : CategoryTheory.Arrow.mk (simplicialUndercategoryFiberRestrict f sourcePoint y) ≅
      CategoryTheory.Arrow.mk (precompositionMap f y) :=
    CategoryTheory.Arrow.isoMk (Iso.refl _) (pointFiberIso _ y) (Category.id_comp _).symm
  exact (trivialKanFibrations.arrow_mk_iso_iff he).2
    (trivialKanFibrations_idArrowPrecomposition S y)

/-- The identity arrow `id_S` is initial in the strict source fiber `fixedSourceArrows S` of
`arrowEndpoint C 0 : Fun(Δ¹, C) ⟶ C`. -/
private theorem isInitial_fixedSourceArrows_id {C : SSet.{u}} [C.Quasicategory] (S : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial (fixedSourceArrows S)
      (strictFiberVertex (arrowEndpoint C 0) (arrowVertexOfEdge (Edge.id S))
        (arrowVertexOfEdge_endpoint_zero (Edge.id S))) := by
  let : (simplicialUndercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let ePt : fixedSourceArrows (SSet.yonedaEquiv (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) ≅
      fixedSourceArrows S :=
    eqToIso (by rw [SSet.yonedaEquiv_const])
  let F : simplicialUndercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C) ⟶ fixedSourceArrows S :=
    fatUndercategoryComparison (SSet.const S) ≫ (fatUndercategoryPointIso (SSet.const S)).hom ≫ ePt.hom
  have hF_eq : SimplicialMap.IsCategoricalEquivalence F :=
    (isCategoricalEquivalence_fatUndercategoryComparison (SSet.const S)).comp
      ((SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _))
  have : (fixedSourceArrows S).Quasicategory := by
    let : InnerFibration (arrowEndpoint C 0) :=
      (isCartesianFibration_arrowEndpoint_zero C).innerFibration
    let hInner : InnerFibration
        (pullback.snd (arrowEndpoint C 0) (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) :=
      (SSet.innerFibration_iff _).2
        (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          ((SSet.innerFibration_iff _).1 inferInstance))
    unfold fixedSourceArrows
    exact @SSet.quasicategory_of_innerFibration _ (Δ[0] : SSet.{u}) _ hInner inferInstance
  have hImage : F.app (op ⦋0⦌) (simplicialUndercategoryIdVertex S) =
      strictFiberVertex (arrowEndpoint C 0) (arrowVertexOfEdge (Edge.id S))
        (arrowVertexOfEdge_endpoint_zero (Edge.id S)) := by
    apply SSet.yonedaEquiv.symm.injective
    apply (fixedSourceArrowsHomEquiv S).injective
    apply Subtype.ext
    rw [fixedSourceArrowsHomEquiv_uncurry, fixedSourceArrowsHomEquiv_uncurry]
    have hL : (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (simplicialUndercategoryIdVertex S))) ≫
        fixedSourceArrowsInclusion S =
        SSet.yonedaEquiv.symm (arrowVertexOfEdge (Edge.id S)) := by
      have h1 : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (simplicialUndercategoryIdVertex S)) =
          SSet.yonedaEquiv.symm (simplicialUndercategoryIdVertex S) ≫ F := by
        rw [← SSet.yonedaEquiv_symm_comp]
      rw [h1]
      suffices hun : MonoidalClosed.uncurry
          ((SSet.yonedaEquiv.symm (simplicialUndercategoryIdVertex S) ≫ F) ≫
            fixedSourceArrowsInclusion S) =
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge (Edge.id S))) by
        rw [← MonoidalClosed.curry_uncurry ((SSet.yonedaEquiv.symm _ ≫ F) ≫ _), hun,
          MonoidalClosed.curry_uncurry]
      have hePt_inc : ePt.hom ≫ fixedSourceArrowsInclusion S =
          fixedSourceArrowsInclusion (SSet.yonedaEquiv (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) := by
        have key : ∀ {a b : C _⦋0⦌} (h : a = b),
            (eqToIso (congrArg fixedSourceArrows h)).hom ≫ fixedSourceArrowsInclusion b =
              fixedSourceArrowsInclusion a := by
          rintro _ _ rfl; exact Category.id_comp _
        exact key (SSet.yonedaEquiv_const S)
      have hAssoc : (SSet.yonedaEquiv.symm (simplicialUndercategoryIdVertex S) ≫ F) ≫
          fixedSourceArrowsInclusion S =
          ((SSet.yonedaEquiv.symm (simplicialUndercategoryIdVertex S) ≫
            fatUndercategoryComparison (SSet.const S)) ≫
            (fatUndercategoryPointIso (SSet.const S)).hom) ≫
            fixedSourceArrowsInclusion (SSet.yonedaEquiv (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) := by
        dsimp only [F]
        simp only [Category.assoc, hePt_inc]
      rw [hAssoc, ← fixedSourceArrowsHomEquiv_uncurry, comp_fatUndercategoryPointIso_hom]
      have hconst : (simplicialUndercategoryHomEquiv (SSet.const S) Δ[0]
          (SSet.yonedaEquiv.symm (simplicialUndercategoryIdVertex S))).val = SSet.const S := by
        rw [← simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryIdVertex,
          Equiv.apply_symm_apply]
      have hfat : (fatUndercategoryHomEquiv (SSet.const S) Δ[0]
          (SSet.yonedaEquiv.symm (simplicialUndercategoryIdVertex S) ≫
            fatUndercategoryComparison (SSet.const S))).val = SSet.const S := by
        rw [fatUndercategoryHomEquiv_comparison, hconst, SSet.comp_const]
      rw [fatUndercategoryPointHomEquiv, Equiv.trans_apply, Equiv.trans_apply,
        LeanFormalizations.Quasicategories.pointFatJoinUnderAdjunction_homEquiv]
      have hcyl := LeanFormalizations.Quasicategories.pointFatJoinUnderHomEquiv_onCylinder
        (X := Under.mk (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
        (a := pointExtensionEquiv (SSet.const S) Δ[0]
          (fatUndercategoryHomEquiv (SSet.const S) Δ[0]
            (SSet.yonedaEquiv.symm (simplicialUndercategoryIdVertex S) ≫
              fatUndercategoryComparison (SSet.const S))))
      have hR : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge (Edge.id S))) =
          SSet.const S := by
        have hconst_arrow : MonoidalClosed.curry (SSet.const S : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ C) =
            SSet.yonedaEquiv.symm (arrowVertexOfEdge (Edge.id S)) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          have hv : (arrowVertexEdge (SSet.yonedaEquiv
              (MonoidalClosed.curry (SSet.const S : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ C)))).edge =
              (Edge.id S).edge := by
            change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u}))
              (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))) = _
            rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, SSet.comp_const]
            change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op S =
              C.map (SimplexCategory.σ (0 : Fin 1)).op S
            exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ C.map φ.op S)
              (Subsingleton.elim _ _)
          have hback : arrowVertexOfEdge (arrowVertexEdge (SSet.yonedaEquiv
              (MonoidalClosed.curry (SSet.const S : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ C)))) =
              SSet.yonedaEquiv (MonoidalClosed.curry (SSet.const S : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ C)) := by
            rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq, arrowVertexEdge_edge_eq,
              Equiv.symm_apply_apply]
            dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
            rw [curry'_uncurry', Equiv.apply_symm_apply]
          rw [← hback, LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq,
            LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq, hv]
        rw [← hconst_arrow, MonoidalClosed.uncurry_curry]
      rw [hR]
      exact hcyl.trans (by
        dsimp only [pointExtensionEquiv, Equiv.coe_fn_mk]
        simp only [hfat, Under.homMk_right, SSet.comp_const])
    have hR : SSet.yonedaEquiv.symm (strictFiberVertex (arrowEndpoint C 0)
        (arrowVertexOfEdge (Edge.id S)) (arrowVertexOfEdge_endpoint_zero (Edge.id S))) ≫
        fixedSourceArrowsInclusion S =
        SSet.yonedaEquiv.symm (arrowVertexOfEdge (Edge.id S)) := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (strictFiberVertex (arrowEndpoint C 0)
        (arrowVertexOfEdge (Edge.id S)) (arrowVertexOfEdge_endpoint_zero (Edge.id S))) ≫
        pullback.fst (arrowEndpoint C 0) (SSet.const S)) = _
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact strictFiberVertex_fst (arrowEndpoint C 0) (arrowVertexOfEdge (Edge.id S))
        (arrowVertexOfEdge_endpoint_zero (Edge.id S))
    rw [hL]
    exact congrArg MonoidalClosed.uncurry hR.symm
  rw [← hImage]
  exact (HigherToposTheory.ZeroToposDisjointCoproducts.isInitial_iff_of_categoricalEquivalences
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).1 hF_eq)
    (simplicialUndercategoryIdVertex S)).1 (isInitial_simplicialUndercategoryIdVertex S)

/-- The identity arrow `id_S` is relatively initial for `arrowEndpoint C 0 : Fun(Δ¹, C) ⟶ C`. -/
theorem isRelativeInitial_arrowEndpoint_zero_id {C : SSet.{u}} [C.Quasicategory] (S : C _⦋0⦌) :
    IsRelativeInitial (arrowEndpoint C 0) (arrowVertexOfEdge (Edge.id S)) := by
  have hiff : IsRelativeInitialVertex (arrowEndpoint C 0) (arrowVertexOfEdge (Edge.id S)) ↔
      IsRelativeInitial (arrowEndpoint C 0) (arrowVertexOfEdge (Edge.id S)) := by
    rw [isRelativeInitial_iff_isRelativeColimit_empty, SSet.comp_const]
    change trivialKanFibrations _ ↔
      trivialKanFibrations (simplicialUndercategoryRelativeComparison _ _ _)
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (simplicialUndercategoryRelativeComparisonIsoShared _ _ _)).symm
  rw [← hiff, isRelativeInitialVertex_iff_boundary]
  intro n a b sq ha
  have hp : IsCartesianFibration (arrowEndpoint C 0) := isCartesianFibration_arrowEndpoint_zero C
  have hfib := isInitial_fixedSourceArrows_id S
  have hfib' : LeanFormalizations.Quasicategories.IsInitial _
      (strictFiberVertex (arrowEndpoint C 0) (a.app (op ⦋0⦌) (boundaryFirstVertex n)) rfl) := by
    rw [← isFiberInitial_iff (arrowEndpoint C 0) rfl, ha,
      isFiberInitial_iff (arrowEndpoint C 0) (arrowVertexOfEdge_endpoint_zero (Edge.id S))]
    exact hfib
  exact hp.hasLift_boundary_of_isInitial_strictFiber sq hfib'

/-- Evaluation at `{0} ⊆ Δ¹` on the strict undercategory fiber
`Z = Fun(Δ¹, C)_{id_S/} ×_{Fun(Δ¹, C)} {g} ⟶ C_{S/} ×_C {g(0)}` is a trivial Kan fibration
(HTT Lemma 7.2.2.25, p. 733: `Hom^L_{Fun(Δ¹, X)}(id_X, g) → Hom^L_X(X, Ỹ)`). -/
theorem trivialKanFibrations_arrowSourceEval {C : SSet.{u}} [C.Quasicategory]
    (S : C _⦋0⦌) (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    trivialKanFibrations
      (simplicialUndercategoryFiberChange (r := SSet.const S)
        (SSet.const (arrowVertexOfEdge (Edge.id S)) : (Δ[0] : SSet.{u}) ⟶ _)
        (𝟙 (Δ[0] : SSet.{u})) (arrowEndpoint C 0)
        (by rw [Category.id_comp, SSet.const_comp, arrowVertexOfEdge_endpoint_zero])
        (SSet.const g) (SSet.const_comp g (arrowEndpoint C 0))) := by
  let c := arrowVertexOfEdge (Edge.id S)
  let p := arrowEndpoint C 0
  have key : ∀ (s : C _⦋0⦌) (hs : p.app (op ⦋0⦌) c = s),
      trivialKanFibrations
        (simplicialUndercategoryFiberChange (r := SSet.const s)
          (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _)
          (𝟙 (Δ[0] : SSet.{u})) p
          (by rw [Category.id_comp, SSet.const_comp, hs])
          (SSet.const g) (SSet.const_comp g p)) := by
    rintro _ rfl
    let s := p.app (op ⦋0⦌) c
    let r := relativeInitialComparison p c
    have hr : trivialKanFibrations r := isRelativeInitial_arrowEndpoint_zero_id S
    let ψ : simplicialUndercategoryFiber (SSet.const c) (SSet.const g) ⟶
        simplicialUndercategoryFiber (SSet.const s) (SSet.const (p.app (op ⦋0⦌) g)) :=
      simplicialUndercategoryFiberChange (r := SSet.const s) (SSet.const c) (𝟙 Δ[0]) p
        (by rw [Category.id_comp, SSet.const_comp]) (SSet.const g) (SSet.const_comp g p)
    let k : simplicialUndercategoryFiber (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
          (SSet.const (p.app (op ⦋0⦌) g)) ⟶
        pullback p (simplicialUndercategoryProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)) :=
      pullback.lift (pullback.snd _ _ ≫ SSet.const g) (pullback.fst _ _)
        (by rw [Category.assoc, SSet.const_comp, ← pullback.condition])
    have hpb : IsPullback (pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (SSet.const g))
        ψ r k := by
      have hcomm : pullback.fst (simplicialUndercategoryProjection (SSet.const c)) (SSet.const g) ≫ r =
          ψ ≫ k := by
        apply pullback.hom_ext
        · rw [Category.assoc, relativeInitialComparison_fst, Category.assoc, pullback.lift_fst,
            simplicialUndercategoryFiberChange_snd_assoc, pullback.condition]
        · rw [Category.assoc, relativeInitialComparison_snd, Category.assoc, pullback.lift_snd,
            simplicialUndercategoryFiberChange_fst]
      refine IsPullback.of_isLimit' ⟨hcomm⟩ (PullbackCone.IsLimit.mk hcomm
        (fun w ↦ pullback.lift w.fst (w.snd ≫ pullback.snd _ _) ?_)
        (fun w ↦ pullback.lift_fst _ _ _)
        (fun w ↦ ?_)
        (fun w m hm₁ hm₂ ↦ ?_))
      · have h1 := congrArg (· ≫ pullback.fst p (simplicialUndercategoryProjection (SSet.const s))) w.condition
        simp only [Category.assoc, k, pullback.lift_fst] at h1
        rw [relativeInitialComparison_fst] at h1
        exact h1
      · apply pullback.hom_ext
        · rw [Category.assoc, simplicialUndercategoryFiberChange_fst, pullback.lift_fst_assoc]
          have h2 := congrArg (· ≫ pullback.snd p (simplicialUndercategoryProjection (SSet.const s))) w.condition
          simp only [Category.assoc, k, pullback.lift_snd] at h2
          rw [relativeInitialComparison_snd] at h2
          exact h2
        · rw [Category.assoc, simplicialUndercategoryFiberChange_snd, pullback.lift_snd]
      · apply pullback.hom_ext
        · rw [hm₁, pullback.lift_fst]
        · rw [pullback.lift_snd, ← hm₂, Category.assoc, simplicialUndercategoryFiberChange_snd]
    exact trivialKanFibrations.of_isPullback hpb hr
  exact key S (arrowVertexOfEdge_endpoint_zero (Edge.id S))

/-! ### The actual arrow-slice diagram of HTT Lemma 7.2.2.25 (pp. 733–734) -/

section ArrowSliceDiagram

variable {C : SSet.{u}} {S Y : C _⦋0⦌}

/-- Push a section `α : id_S ⟶ f` in `C_{/S}` into the arrow quasicategory `Fun(Δ¹, C)` via
`overcategoryArrow (SSet.const S)`. -/
@[expose] def sectionArrow
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) :
    ArrowShape.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  α ≫ overcategoryArrow (SSet.const S)

@[reassoc]
theorem sectionArrow_arrowEndpoint_one
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) :
    sectionArrow α ≫ arrowEndpoint C 1 = SSet.const S := by
  rw [sectionArrow, Category.assoc, overcategoryArrow_arrowEndpoint_one, SSet.comp_const]

@[reassoc]
theorem sourcePoint_sectionArrow
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (hα₀ : sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S))) :
    sourcePoint ≫ sectionArrow α = SSet.const (arrowVertexOfEdge (Edge.id S)) := by
  rw [sectionArrow, ← Category.assoc, hα₀, SSet.const_comp, overcategoryArrow_app_id]

/-- The ambient mapping space `Z' = Fun(Δ¹, C)_{α/} ×_{Fun(Δ¹, C)} {g}` of HTT Lemma 7.2.2.25
(printed p. 733), preserved distinctly from the identity-band summand `Z''` per Hub `#3662`. -/
abbrev arrowMappingAmbient
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) : SSet.{u} :=
  CompositionSpace (sectionArrow α) (SSet.const g)

/-- The target mapping space `Z = Fun(Δ¹, C)_{id_S/} ×_{Fun(Δ¹, C)} {g}` of HTT Lemma 7.2.2.25
(printed p. 733). -/
abbrev arrowMappingBase
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) : SSet.{u} :=
  simplicialUndercategoryFiber (sourcePoint ≫ sectionArrow α) (SSet.const g)

/-- The upper base `B'' = C_{id_S/} ×_C {Y}` of HTT Lemma 7.2.2.25 (printed p. 733). -/
abbrev baseMappingAmbient (S Y : C _⦋0⦌) : SSet.{u} :=
  simplicialUndercategoryFiber (SSet.const S : ArrowShape.{u} ⟶ C) (SSet.const Y)

/-- The lower base `B = C_{S/} ×_C {Y}` of HTT Lemma 7.2.2.25 (printed p. 733). -/
abbrev baseMappingTarget (S Y : C _⦋0⦌) : SSet.{u} :=
  simplicialUndercategoryFiber
    (sourcePoint ≫ (SSet.const S : ArrowShape.{u} ⟶ C)) (SSet.const Y)

/-- Ambient precomposition `θ' : Z' ⟶ Z` induced by restricting along `sourcePoint : Δ[0] ⟶ Δ[1]`. -/
@[expose] def arrowPrecompositionMap
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    arrowMappingAmbient α g ⟶ arrowMappingBase α g :=
  simplicialUndercategoryFiberRestrict (sectionArrow α) sourcePoint (SSet.const g)

/-- Target evaluation `ψ' : Z' ⟶ B''` induced by `arrowEndpoint C 1 : Fun(Δ¹, C) ⟶ C`. -/
@[expose] def arrowTargetEvalAmbient
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y) :
    arrowMappingAmbient α g ⟶ baseMappingAmbient S Y :=
  simplicialUndercategoryFiberChange (sectionArrow α) (𝟙 ArrowShape.{u}) (arrowEndpoint C 1)
    (by rw [Category.id_comp, sectionArrow_arrowEndpoint_one])
    (SSet.const g) (by rw [SSet.const_comp, hg₁])

/-- Target evaluation `ψ : Z ⟶ B` induced by `arrowEndpoint C 1 : Fun(Δ¹, C) ⟶ C`. -/
@[expose] def arrowTargetEvalBase
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y) :
    arrowMappingBase α g ⟶ baseMappingTarget S Y :=
  simplicialUndercategoryFiberChange (sourcePoint ≫ sectionArrow α) (𝟙 (Δ[0] : SSet.{u}))
    (arrowEndpoint C 1)
    (by rw [Category.id_comp, Category.assoc, sectionArrow_arrowEndpoint_one])
    (SSet.const g) (by rw [SSet.const_comp, hg₁])

/-- Base restriction `q : B'' ⟶ B` induced by restricting along `sourcePoint`. -/
@[expose] def baseIdRestriction (S Y : C _⦋0⦌) :
    baseMappingAmbient S Y ⟶ baseMappingTarget S Y :=
  simplicialUndercategoryFiberRestrict (SSet.const S : ArrowShape.{u} ⟶ C) sourcePoint
    (SSet.const Y)

/-- The arrow-slice square `θ' ≫ ψ = ψ' ≫ q` of HTT Lemma 7.2.2.25 (printed p. 733) commutes
strictly. -/
theorem arrowPrecompositionMap_comp_arrowTargetEvalBase
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y) :
    arrowPrecompositionMap α g ≫ arrowTargetEvalBase α g hg₁ =
      arrowTargetEvalAmbient α g hg₁ ≫ baseIdRestriction S Y := by
  apply pullback.hom_ext
  · simp only [arrowPrecompositionMap, arrowTargetEvalBase, arrowTargetEvalAmbient,
      baseIdRestriction, Category.assoc, simplicialUndercategoryFiberChange_fst]
    apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [← Category.assoc, ← Category.assoc, simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_change, simplicialUndercategoryFiberRestrict,
      simplicialUndercategoryFiberChange_fst, simplicialUndercategoryFiberChange_fst,
      simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      Category.assoc]
  · simp only [arrowPrecompositionMap, arrowTargetEvalBase, arrowTargetEvalAmbient,
      baseIdRestriction, Category.assoc, simplicialUndercategoryFiberChange_snd]

/-- The terminal comparison `Z' ⟶ Map_{Fun(Δ¹, C)}(f, g)` is a trivial Kan fibration
(HTT Lemma 7.2.2.25, p. 733). -/
@[expose] def arrowMappingAmbientToLeftMapping
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    arrowMappingAmbient α g ⟶
      leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g :=
  terminalComparison (sectionArrow α) (SSet.const g) ≫
    (eqToIso (by rw [SSet.yonedaEquiv_const])).hom

theorem trivialKanFibrations_arrowMappingAmbientToLeftMapping [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    trivialKanFibrations (arrowMappingAmbientToLeftMapping α g) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_terminalComparison (sectionArrow α) (SSet.const g))
    (trivialKanFibrations.of_isIso _)

/-- Evaluation at `{0} ⊆ Δ¹` identifies `Z` with `Map_C(S, g(0))` via a trivial Kan fibration
(HTT Lemma 7.2.2.25, p. 733). -/
@[expose] def arrowMappingBaseToSourceMapping
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (hα₀ : sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    arrowMappingBase α g ⟶ leftMappingSpace S ((arrowEndpoint C 0).app (op ⦋0⦌) g) :=
  (eqToIso (by dsimp only [arrowMappingBase]; rw [sourcePoint_sectionArrow α hα₀])).hom ≫
    simplicialUndercategoryFiberChange (r := SSet.const S)
      (SSet.const (arrowVertexOfEdge (Edge.id S)) : (Δ[0] : SSet.{u}) ⟶ _)
      (𝟙 (Δ[0] : SSet.{u})) (arrowEndpoint C 0)
      (by rw [Category.id_comp, SSet.const_comp, arrowVertexOfEdge_endpoint_zero])
      (SSet.const g) (SSet.const_comp g (arrowEndpoint C 0)) ≫
    (simplicialUndercategoryPointFiberIsoLeftMappingSpace S
      ((arrowEndpoint C 0).app (op ⦋0⦌) g)).hom

theorem trivialKanFibrations_arrowMappingBaseToSourceMapping [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (hα₀ : sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    trivialKanFibrations (arrowMappingBaseToSourceMapping α hα₀ g) :=
  trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_arrowSourceEval S g)
      (trivialKanFibrations.of_isIso _))

theorem kanComplex_baseMappingAmbient [C.Quasicategory] (S Y : C _⦋0⦌) :
    (baseMappingAmbient S Y).KanComplex :=
  kanComplex_simplicialUndercategoryFiber _ _

theorem kanComplex_baseMappingTarget [C.Quasicategory] (S Y : C _⦋0⦌) :
    (baseMappingTarget S Y).KanComplex :=
  kanComplex_simplicialUndercategoryFiber _ _

theorem fibration_arrowTargetEvalAmbient [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y) :
    Fibration (arrowTargetEvalAmbient α g hg₁) := by
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact fibration_simplicialUndercategoryFiberChange_id (sectionArrow α) (arrowEndpoint C 1)
    (by rw [Category.id_comp, sectionArrow_arrowEndpoint_one]) (SSet.const g)
    (by rw [SSet.const_comp, hg₁])

theorem fibration_arrowTargetEvalBase [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y) :
    Fibration (arrowTargetEvalBase α g hg₁) := by
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact fibration_simplicialUndercategoryFiberChange_id (sourcePoint ≫ sectionArrow α)
    (arrowEndpoint C 1) (by rw [Category.id_comp, Category.assoc, sectionArrow_arrowEndpoint_one])
    (SSet.const g) (by rw [SSet.const_comp, hg₁])

theorem trivialKanFibrations_baseIdRestriction [C.Quasicategory] (S Y : C _⦋0⦌) :
    trivialKanFibrations (baseIdRestriction S Y) :=
  trivialKanFibrations_idArrowRestriction S Y

end ArrowSliceDiagram

end SimplicialDiagram

/-! ## Section 2: Strict vertex-fiber comparisons with `UndercategoryMappingFiber` -/

section StrictFiberComparisons

/-- Two morphisms out of a join into a standard simplex agree whenever their restrictions to both
join summands agree. -/
private theorem hom_eq_of_inl_inr_stdSimplex {K U : SSet.{u}} {m : ℕ}
    {f₁ f₂ : simplicialJoin K U ⟶ (Δ[m] : SSet.{u})}
    (hl : simplicialJoinInl K U ≫ f₁ = simplicialJoinInl K U ≫ f₂)
    (hr : simplicialJoinInr K U ≫ f₁ = simplicialJoinInr K U ≫ f₂) :
    f₁ = f₂ := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  rcases simplicialJoin_vertex_mem_range K U x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (congr_app hl (op ⦋0⦌)) y
  · exact ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) y

/-- Pulling back `δ 0 : Δ[0] ⟶ Δ[1]` (the terminal vertex `{1}`) along any Kan fibration yields a
weak homotopy equivalence. -/
private theorem simplicialGeometricWeakEquivalences_pullback_fst_δ_zero
    {E : SSet.{u}} (π : E ⟶ (Δ[1] : SSet.{u})) [Fibration π] :
    simplicialGeometricWeakEquivalences (pullback.fst π (stdSimplex.δ (0 : Fin 2))) := by
  have hL : IsLeftFibration π := by
    intro n i hi
    exact (HomotopicalAlgebra.fibration_iff π).1 inferInstance (horn (n + 1) i).ι
      (by
        simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
        exact ⟨n, MorphismProperty.ofHoms.mk i⟩)
  have hSmooth : IsSmooth π := isSmooth_of_isLeftFibration hL
  have hRightAnod : IsRightAnodyne (stdSimplex.{u}.δ (0 : Fin 2)) := by
    have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    rw [hδ]
    exact isRightAnodyne_const_stdSimplex_last 1
  have hCof : IsCofinal (stdSimplex.{u}.δ (0 : Fin 2)) :=
    (isCofinal_iff_isRightCofinal _).2
      (LeanFormalizations.Quasicategories.isRightCofinal_of_rightAnodyne
        ((isRightAnodyne_iff_rightAnodyneExtensions _).1 hRightAnod))
  exact simplicialGeometricWeakEquivalences_of_isCofinal
    (hCof.of_isPullback_isSmooth (IsPullback.of_hasPullback π (stdSimplex.δ (0 : Fin 2))).flip hSmooth)

/-- Reassociated helper for `simplicialJoinInl_naturality`. -/
private theorem simplicialJoinInl_naturality_assoc {A B C D : SSet.{u}}
    (f : A ⟶ C) (g : B ⟶ D) {E : SSet.{u}} (h : simplicialJoin C D ⟶ E) :
    simplicialJoinInl A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫ h =
      f ≫ simplicialJoinInl C D ≫ h := by
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]

/-- Reassociated helper for `simplicialJoinInr_naturality`. -/
private theorem simplicialJoinInr_naturality_assoc {A B C D : SSet.{u}}
    (f : A ⟶ C) (g : B ⟶ D) {E : SSet.{u}} (h : simplicialJoin C D ⟶ E) :
    simplicialJoinInr A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫ h =
      g ≫ simplicialJoinInr C D ≫ h := by
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]

/-- Reassociated helper for `simplicialJoinStdIso_inl`. -/
private theorem simplicialJoinStdIso_inl_assoc (p q : ℕ) {E : SSet.{u}}
    (h : (Δ[p + q + 1] : SSet.{u}) ⟶ E) :
    simplicialJoinInl (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) ≫
        (simplicialJoinStdIso.{u} p q).hom ≫ h =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌) ≫ h := by
  rw [← Category.assoc, simplicialJoinStdIso_inl]

/-- Reassociated helper for `simplicialJoinStdIso_inr`. -/
private theorem simplicialJoinStdIso_inr_assoc (p q : ℕ) {E : SSet.{u}}
    (h : (Δ[p + q + 1] : SSet.{u}) ⟶ E) :
    simplicialJoinInr (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) ≫
        (simplicialJoinStdIso.{u} p q).hom ≫ h =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌) ≫ h := by
  rw [← Category.assoc, simplicialJoinStdIso_inr]

/-- Pointwise evaluation of a constant simplicial map on vertices. -/
theorem const_app_zero {X M : SSet.{u}} (y : M _⦋0⦌) (v : X _⦋0⦌) :
    (SSet.const y : X ⟶ M).app (op ⦋0⦌) v = y := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) y)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  exact h

/-- Pointwise evaluation of `overcategoryArrow_arrowEndpoint_one`. -/
theorem overcategoryArrow_app_arrowEndpoint_one {C : SSet.{u}} (S : C _⦋0⦌)
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (arrowEndpoint C 1).app (op ⦋0⦌) ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g') = S := by
  have h := ConcreteCategory.congr_hom
    (congr_app (overcategoryArrow_arrowEndpoint_one S) (op ⦋0⦌)) g'
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h.trans (const_app_zero S g')

/-- Pulling back `δ 1 : Δ[0] ⟶ Δ[1]` (the initial vertex `{0}`) along any Kan fibration yields a
weak homotopy equivalence. -/
private theorem simplicialGeometricWeakEquivalences_pullback_fst_δ_one
    {E : SSet.{u}} (π : E ⟶ (Δ[1] : SSet.{u})) [Fibration π] :
    simplicialGeometricWeakEquivalences (pullback.fst π (stdSimplex.δ (1 : Fin 2))) := by
  have hR : IsRightFibration π :=
    (isRightFibration_iff_rightFibrations π).2 (rightFibrations_of_fibration π)
  have hSmoothOp : IsSmooth (SSet.opFunctor.map π) := isProper_of_isRightFibration hR
  have hLeftCof : LeanFormalizations.Quasicategories.IsLeftCofinal (stdSimplex.{u}.δ (1 : Fin 2)) :=
    LeanFormalizations.Quasicategories.isLeftCofinal_initialEndpoint
  have hCofOp : IsCofinal (SSet.opFunctor.map (stdSimplex.{u}.δ (1 : Fin 2))) :=
    (isLeftCofinal_iff_isCofinal_opFunctor _).1 hLeftCof
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hPulledOp : IsCofinal (SSet.opFunctor.map (pullback.fst π (stdSimplex.δ (1 : Fin 2)))) :=
    hCofOp.of_isPullback_isSmooth
      (SSet.opFunctor.{u}.map_isPullback (IsPullback.of_hasPullback π (stdSimplex.δ (1 : Fin 2))).flip)
      hSmoothOp
  exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).1
    (simplicialGeometricWeakEquivalences_of_isCofinal hPulledOp)

/-- Pulling back the undercategory projection `M_{a/} ⟶ M` along a `p`-Cartesian edge `e : Δ[1] ⟶ M`
over `δ 0 : Δ[1] ⟶ Δ[2]` yields a Kan fibration over `Δ[1]` whenever `p(a) ≤ 1` in `Δ[2]`. -/
private theorem fibration_undercategoryProjection_pullback_cartesian
    {M : SSet.{u}} [M.Quasicategory]
    (p : M ⟶ (Δ[2] : SSet.{u})) [SSet.InnerFibration p]
    (a : (Δ[0] : SSet.{u}) ⟶ M)
    (ha : (stdSimplex.obj₀Equiv (SSet.yonedaEquiv (a ≫ p))).val ≤ 1)
    (e : (Δ[1] : SSet.{u}) ⟶ M) (he : IsCartesianEdge p e)
    (he_base : e ≫ p = stdSimplex.δ (0 : Fin 3)) :
    Fibration (pullback.snd (simplicialUndercategoryProjection a) e) := by
  let π := pullback.snd (simplicialUndercategoryProjection a) e
  rw [HomotopicalAlgebra.fibration_iff]
  intro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  rcases h with ⟨n, ⟨k⟩⟩
  by_cases hk : k.val < n + 1
  · let : HasLiftingProperty (horn (n + 1) k).ι (simplicialUndercategoryProjection a) :=
      isLeftFibration_simplicialUndercategoryProjection a n k hk
    exact (IsPullback.of_hasPullback (simplicialUndercategoryProjection a) e).hasLiftingProperty
      (horn (n + 1) k).ι
  · have hklast : k = Fin.last (n + 1) := by
      apply Fin.ext
      have := k.isLt
      simp only [Fin.val_last]
      omega
    subst hklast
    refine ⟨fun {u f} sq ↦ ?_⟩
    -- Unpack `u : Λ[n + 1, n + 1] ⟶ M_{a/} ×_M Δ[1]` into a cone `Δ[0] ⋆ Λ[n + 1, n + 1] ⟶ M`.
    let Φ₀ : simplicialJoin (Δ[0] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ M :=
      (simplicialUndercategoryHomEquiv a _ (u ≫ pullback.fst _ _)).val
    have hΦ₀_inl : simplicialJoinInl _ _ ≫ Φ₀ = a :=
      (simplicialUndercategoryHomEquiv a _ (u ≫ pullback.fst _ _)).property
    have hΦ₀_inr : simplicialJoinInr _ _ ≫ Φ₀ = (horn (n + 1) (Fin.last (n + 1))).ι ≫ (f ≫ e) := by
      rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
        ← Category.assoc, sq.w, Category.assoc]
    -- Glue `Φ₀` and `f ≫ e` onto the enlarged last outer horn `Λ[n + 2, n + 2]`.
    have hpo := prefixPointJoinHorn_isPushout.{u} (n := n) (Fin.last (n + 1))
    let d : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ M :=
      hpo.desc Φ₀ (f ≫ e) hΦ₀_inr
    have hd_join : prefixPointJoinHornToHorn (Fin.last (n + 1)) ≫ d = Φ₀ :=
      hpo.inl_desc Φ₀ (f ≫ e) hΦ₀_inr
    have hd_base : prefixPointJoinBaseToHorn (Fin.last (n + 1)) ≫ d = f ≫ e :=
      hpo.inr_desc Φ₀ (f ≫ e) hΦ₀_inr
    -- Build the base simplex `c : Δ[n + 2] ⟶ Δ[2]` over `d ≫ p`.
    let aIdx : Fin 3 := stdSimplex.obj₀Equiv (SSet.yonedaEquiv (a ≫ p))
    let fHom : Fin (n + 2) →o Fin 2 := stdSimplex.asOrderHom (SSet.yonedaEquiv f)
    have hf_map : f = stdSimplex.map (SimplexCategory.Hom.mk fHom) := by
      apply SSet.yonedaEquiv.injective
      ext i
      rfl
    let cHom : Fin (n + 3) →o Fin 3 :=
      { toFun := fun j ↦ Fin.cases aIdx (fun i ↦ (fHom i).succ) j
        monotone' := fun j₁ j₂ ↦ by
          refine Fin.cases ?_ (fun i₁ ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun i₂ ↦ ?_) j₂ <;> intro hj
          · exact le_rfl
          · exact le_trans ha (Fin.succ_le_succ_iff.2 (Fin.zero_le _))
          · exact absurd hj (not_le.2 (Fin.succ_pos i₁))
          · exact Fin.succ_le_succ_iff.2 (fHom.monotone (Fin.succ_le_succ_iff.1 hj)) }
    let c : (Δ[n + 2] : SSet.{u}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.Hom.mk cHom)
    have hδ0_c : stdSimplex.δ (0 : Fin (n + 3)) ≫ c = f ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [hf_map]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 3))) ≫
          stdSimplex.map (SimplexCategory.Hom.mk cHom) =
        stdSimplex.map (SimplexCategory.Hom.mk fHom) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      exact congrArg stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
    have hhi : prefixPointJoinHornToHorn.{u} (Fin.last (n + 1)) ≫
        (horn (n + 2) (Fin.last (n + 2))).ι =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) ≫
          (prefixPointJoinStdIso (n + 1)).hom :=
      prefixPointJoinHornToHorn_ι (Fin.last (n + 1))
    have hbi : prefixPointJoinBaseToHorn.{u} (Fin.last (n + 1)) ≫
        (horn (n + 2) (Fin.last (n + 2))).ι = stdSimplex.δ (0 : Fin (n + 3)) :=
      prefixPointJoinBaseToHorn_ι (Fin.last (n + 1))
    have hΦ₀_p : Φ₀ ≫ p =
        (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) ≫
          (prefixPointJoinStdIso (n + 1)).hom) ≫ c := by
      apply hom_eq_of_inl_inr_stdSimplex
      · rw [← Category.assoc, hΦ₀_inl]
        have hpt : simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ≫
            (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) ≫
              (prefixPointJoinStdIso (n + 1)).hom) =
            stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0) := by
          have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ≫
              simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) =
              simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) := by
            rw [simplicialJoinInl_naturality, Category.id_comp]
          change (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ≫
              simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι)) ≫
            (prefixPointJoinStdIso (n + 1)).hom = _
          rw [h1]
          exact LeanFormalizations.Quasicategories.prefixPointJoinStdIso_point (n + 1)
        rw [← Category.assoc, hpt]
        change a ≫ p = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0) ≫
          stdSimplex.map (SimplexCategory.Hom.mk cHom)
        rw [← stdSimplex.map_comp]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.obj₀Equiv.injective
        rfl
      · rw [← Category.assoc, hΦ₀_inr, Category.assoc, Category.assoc, he_base, ← hδ0_c,
          ← Category.assoc]
        have h1 : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ≫
            (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) ≫
              (prefixPointJoinStdIso (n + 1)).hom) =
            (horn (n + 1) (Fin.last (n + 1))).ι ≫ stdSimplex.δ (0 : Fin (n + 3)) := by
          have ha1 : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ≫
              simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) =
              (horn (n + 1) (Fin.last (n + 1))).ι ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n + 1] :=
            simplicialJoinInr_naturality _ _
          have ha2 : ((horn (n + 1) (Fin.last (n + 1))).ι ≫
                LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n + 1]) ≫
              (prefixPointJoinStdIso (n + 1)).hom =
              (horn (n + 1) (Fin.last (n + 1))).ι ≫ stdSimplex.δ (0 : Fin (n + 3)) := by
            rw [Category.assoc, prefixPointJoinStdIso_base]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (prefixPointJoinStdIso (n + 1)).hom) ha1).trans ha2)
        rw [← Category.assoc, h1, Category.assoc]
    have hsq_p : CommSq d (horn (n + 2) (Fin.last (n + 2))).ι p c := by
      refine ⟨hpo.hom_ext ?_ ?_⟩
      · have hl1 : prefixPointJoinHornToHorn (Fin.last (n + 1)) ≫ d ≫ p = Φ₀ ≫ p := by
          rw [← Category.assoc, hd_join]; rfl
        have hl2 : prefixPointJoinHornToHorn (Fin.last (n + 1)) ≫
            (horn (n + 2) (Fin.last (n + 2))).ι ≫ c =
            (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) ≫
              (prefixPointJoinStdIso (n + 1)).hom) ≫ c := by
          rw [← Category.assoc, hhi]; rfl
        exact hl1.trans (hΦ₀_p.trans hl2.symm)
      · rw [← Category.assoc, hd_base, Category.assoc, he_base, ← hδ0_c, ← Category.assoc, hbi]
    -- Identify the final edge of `d` as either degenerate or equal to `e`, hence `p`-Cartesian.
    let lastEdgeInBase : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
      stdSimplex.map (SimplexCategory.Hom.mk
        { toFun := fun j ↦ if j = 0 then (Fin.last n).castSucc else Fin.last (n + 1)
          monotone' := fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all [Fin.le_last] })
    let castHorn : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ≅
        (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) :=
      eqToIso (by rw [Nat.zero_add])
    let castSimp : (Δ[0 + n + 2] : SSet.{u}) ≅ (Δ[n + 2] : SSet.{u}) :=
      eqToIso (by rw [Nat.zero_add])
    have hcast_ι : castHorn.hom ≫ (horn (n + 2) (Fin.last (n + 2))).ι =
        (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ castSimp.hom := by
      have key : ∀ (m : ℕ) (hm : m = n),
          (eqToIso (congrArg (fun k ↦ (Λ[k + 2, Fin.last (k + 2)] : SSet.{u})) hm)).hom ≫
            (horn (n + 2) (Fin.last (n + 2))).ι =
          (horn (m + 2) (Fin.last (m + 2))).ι ≫
            (eqToIso (congrArg (fun k ↦ (Δ[k + 2] : SSet.{u})) hm)).hom := by
        rintro _ rfl; simp
      exact key (0 + n) (Nat.zero_add n)
    have hlast_eq : (lastOuterHornFinalEdge n ≫ castHorn.hom) ≫ d = lastEdgeInBase ≫ f ≫ e := by
      have hfac : lastOuterHornFinalEdge n ≫ castHorn.hom =
          lastEdgeInBase ≫ prefixPointJoinBaseToHorn (Fin.last (n + 1)) := by
        apply (cancel_mono (horn (n + 2) (Fin.last (n + 2))).ι).1
        rw [Category.assoc, Category.assoc, hcast_ι, hbi]
        have key : ∀ (m : ℕ) (hm : m = n),
            (lastOuterHornFinalEdge n ≫
              (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫
              (eqToIso (congrArg (fun k ↦ (Δ[k + 2] : SSet.{u})) (by omega : 0 + n = m))).hom) =
            (stdSimplex.map (SimplexCategory.Hom.mk
              { toFun := fun j : Fin 2 ↦ if j = 0 then (Fin.last m).castSucc else Fin.last (m + 1)
                monotone' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [Fin.le_last] }) ≫
              stdSimplex.δ (0 : Fin (m + 3))) := by
          intro m hm
          have h0 : 0 + n = m := by omega
          subst h0
          simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
          rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion n]
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro j
          fin_cases j <;> rfl
        exact key n rfl
      rw [hfac, Category.assoc, hd_base]
    have hCartFinal : IsCartesianEdge p ((lastOuterHornFinalEdge n ≫ castHorn.hom) ≫ d) := by
      rw [hlast_eq]
      have hle : fHom (Fin.last n).castSucc ≤ fHom (Fin.last (n + 1)) :=
        fHom.monotone (Fin.le_last _)
      have h_cases : (lastEdgeInBase ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 0)) ∨
          (lastEdgeInBase ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm 1)) ∨
          (lastEdgeInBase ≫ f = 𝟙 (Δ[1] : SSet.{u})) := by
        generalize hj₀ : fHom (Fin.last n).castSucc = j₀ at hle
        generalize hj₁ : fHom (Fin.last (n + 1)) = j₁ at hle
        rw [hf_map]
        dsimp only [lastEdgeInBase]
        rw [← stdSimplex.map_comp]
        fin_cases j₀ <;> fin_cases j₁
        · left
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro j
          fin_cases j
          · change fHom (Fin.last n).castSucc = 0; exact hj₀
          · change fHom (Fin.last (n + 1)) = 0; exact hj₁
        · right; right
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro j
          fin_cases j
          · change fHom (Fin.last n).castSucc = 0; exact hj₀
          · change fHom (Fin.last (n + 1)) = 1; exact hj₁
        · exact absurd hle (by decide)
        · right; left
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro j
          fin_cases j
          · change fHom (Fin.last n).castSucc = 1; exact hj₀
          · change fHom (Fin.last (n + 1)) = 1; exact hj₁
      rcases h_cases with h0 | h1 | hid
      · rw [← Category.assoc, h0, SSet.const_comp]
        exact isPCartesianEdge_const p _
      · rw [← Category.assoc, h1, SSet.const_comp]
        exact isPCartesianEdge_const p _
      · rw [← Category.assoc, hid, Category.id_comp]
        exact he
    have hsq_p' : CommSq (castHorn.hom ≫ d) (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p
        (castSimp.hom ≫ c) :=
      ⟨by rw [Category.assoc, hsq_p.w, ← Category.assoc, hcast_ι, Category.assoc]⟩
    have hLift' := (LeanFormalizations.Quasicategories.isCartesianEdge_iff_hasLift_lastOuterHorn p _).1
      ((isCartesianEdge_iff_shared p _).1 hCartFinal) n hsq_p' (Category.assoc _ _ _).symm
    obtain ⟨L'⟩ := hLift'.exists_lift
    let L : CommSq.LiftStruct hsq_p :=
      { l := castSimp.inv ≫ L'.l
        fac_left := by
          have h1 : (horn (n + 2) (Fin.last (n + 2))).ι ≫ castSimp.inv =
              castHorn.inv ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι := by
            rw [Iso.eq_inv_comp, ← Category.assoc, hcast_ι, Category.assoc, Iso.hom_inv_id,
              Category.comp_id]
          rw [← Category.assoc, h1, Category.assoc, L'.fac_left, Iso.inv_hom_id_assoc]
        fac_right := by
          rw [Category.assoc, L'.fac_right, Iso.inv_hom_id_assoc] }
    let Ψ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) ⟶ M :=
      (prefixPointJoinStdIso (n + 1)).hom ≫ L.l
    have hΨ_join : simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) ≫
        Ψ = Φ₀ := by
      have hcomp : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          (horn (n + 1) (Fin.last (n + 1))).ι) ≫ ((prefixPointJoinStdIso (n + 1)).hom ≫ L.l) =
          (prefixPointJoinHornToHorn (Fin.last (n + 1)) ≫ (horn (n + 2) (Fin.last (n + 2))).ι) ≫
            L.l :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ L.l) hhi.symm)
      exact hcomp.trans (by rw [Category.assoc, L.fac_left, hd_join])
    have hΨ_inl : simplicialJoinInl _ _ ≫ Ψ = a := by
      have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (horn (n + 1) (Fin.last (n + 1))).ι) =
          simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[n + 1] : SSet.{u}) := by
        rw [simplicialJoinInl_naturality, Category.id_comp]
      rw [← h1, Category.assoc, hΨ_join, hΦ₀_inl]
    have hΨ_inr : simplicialJoinInr _ _ ≫ Ψ = f ≫ e := by
      have hcomp : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u})
          (Δ[n + 1] : SSet.{u}) ≫ ((prefixPointJoinStdIso (n + 1)).hom ≫ L.l) =
          (prefixPointJoinBaseToHorn (Fin.last (n + 1)) ≫ (horn (n + 2) (Fin.last (n + 2))).ι) ≫
            L.l := by
        rw [hbi, ← prefixPointJoinStdIso_base (n + 1), Category.assoc]
      exact hcomp.trans (by rw [Category.assoc, L.fac_left, hd_base])
    let l : (Δ[n + 1] : SSet.{u}) ⟶ pullback (simplicialUndercategoryProjection a) e :=
      pullback.lift ((simplicialUndercategoryHomEquiv a _).symm ⟨Ψ, hΨ_inl⟩) f (by
        rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, hΨ_inr])
    refine CommSq.HasLift.mk' ⟨l, ?_, pullback.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv a _).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      exact hΨ_join
    · rw [Category.assoc, pullback.lift_snd]
      exact sq.w.symm

/-! ### Triangle pullback `M_β` and strict fiber identifications for a vertex `b : Δ[0] ⟶ B''` -/

section VertexFiberComparison

variable {C : SSet.{u}} {S Y : C _⦋0⦌}

/-- Standard `2`-simplex identification `ArrowShape ⋆ Δ[0] ≅ Δ[2]`. -/
@[expose] def arrowTriangleIso :
    simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u}) ≅ (Δ[2] : SSet.{u}) :=
  simplicialJoinBifunctor.mapIso (arrowShapeIso.{u}.prod (Iso.refl (Δ[0] : SSet.{u}))) ≪≫
    simplicialJoinStdIso 1 0

/-- The `2`-simplex `β : ArrowShape ⋆ Δ[0] ⟶ C` encoded by a vertex `b : Δ[0] ⟶ B''`. -/
@[expose] def baseTriangleOfVertex (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u}) ⟶ C :=
  (simplicialUndercategoryHomEquiv (SSet.const S : ArrowShape.{u} ⟶ C) Δ[0]
    (b ≫ pullback.fst _ _)).val

@[reassoc]
theorem baseTriangleOfVertex_inl (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) ≫ baseTriangleOfVertex b = SSet.const S :=
  (simplicialUndercategoryHomEquiv (SSet.const S : ArrowShape.{u} ⟶ C) Δ[0]
    (b ≫ pullback.fst _ _)).property

@[reassoc]
theorem baseTriangleOfVertex_inr (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialJoinInr ArrowShape.{u} (Δ[0] : SSet.{u}) ≫ baseTriangleOfVertex b = SSet.const Y := by
  rw [baseTriangleOfVertex, ← simplicialUndercategoryProjection_homEquiv, Category.assoc,
    pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The `1 → 2` edge `h' : S ⟶ Y` of the triangle `baseTriangleOfVertex b`. -/
@[expose] def fiberTargetEdgeOfVertex (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    Edge S Y :=
  Edge.mk
    (SSet.yonedaEquiv (arrowShapeIso.inv ≫
      simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      baseTriangleOfVertex b))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.{u}.inv = sourcePoint := by
        rw [← sourcePoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h0, Category.assoc]
      dsimp only [sourcePoint]
      rw [simplicialJoinInl_naturality_assoc, baseTriangleOfVertex_inl, SSet.comp_const,
        SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.{u}.inv = targetPoint := by
        rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h1, Category.assoc]
      dsimp only [targetPoint]
      rw [simplicialJoinInr_naturality_assoc, Category.id_comp, baseTriangleOfVertex_inr,
        SSet.yonedaEquiv_const])

theorem yonedaEquiv_symm_fiberTargetEdgeOfVertex
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge =
      arrowShapeIso.inv ≫
        simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        baseTriangleOfVertex b :=
  Equiv.symm_apply_apply _ _

/-- The pullback quasicategory `M_β := Fun(Δ¹, C) ×_C (ArrowShape ⋆ Δ[0])` over the base triangle
of `b`. -/
abbrev trianglePullback (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) : SSet.{u} :=
  pullback (arrowEndpoint C 1) (baseTriangleOfVertex b)

theorem quasicategory_trianglePullback [C.Quasicategory]
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (trianglePullback b).Quasicategory := by
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let hInner : InnerFibration (pullback.snd (arrowEndpoint C 1) (baseTriangleOfVertex b)) :=
    (SSet.innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((SSet.innerFibration_iff _).1 inferInstance))
  let hIsoInner : InnerFibration arrowTriangleIso.{u}.hom :=
    (SSet.innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
  let : (simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u})).Quasicategory :=
    @SSet.quasicategory_of_innerFibration _ (Δ[2] : SSet.{u}) arrowTriangleIso.hom hIsoInner inferInstance
  exact @SSet.quasicategory_of_innerFibration _ _ _ hInner inferInstance

/-- Lift the section arrow `sectionArrow α` to `trianglePullback b` over `0 → 1`. -/
@[expose] def sectionInTriangle
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    ArrowShape.{u} ⟶ trianglePullback b :=
  pullback.lift (sectionArrow α) (simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}))
    (by rw [sectionArrow_arrowEndpoint_one, baseTriangleOfVertex_inl])

/-- Lift the target arrow `g` to `trianglePullback b` over vertex `2`. -/
@[expose] def targetInTriangle
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (Δ[0] : SSet.{u}) ⟶ trianglePullback b :=
  pullback.lift (SSet.const g) (simplicialJoinInr ArrowShape.{u} (Δ[0] : SSet.{u}))
    (by rw [SSet.const_comp, hg₁, baseTriangleOfVertex_inr])

/-- Embed any vertex `g'` of `C_{/S}` into `trianglePullback b` over vertex `1`. -/
@[expose] def sliceVertexInTriangle
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (Δ[0] : SSet.{u}) ⟶ trianglePullback b :=
  pullback.lift
    (SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g'))
    (targetPoint ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}))
    (by
      rw [SSet.const_comp, Category.assoc, baseTriangleOfVertex_inl, SSet.comp_const]
      exact congrArg SSet.const (overcategoryArrow_app_arrowEndpoint_one S g'))

/-- Forward map of `fiberAmbientIso`. -/
private def fiberAmbientToFun
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    pullback (arrowTargetEvalAmbient α g hg₁) b ⟶
      CompositionSpace (sectionInTriangle α b) (targetInTriangle g hg₁ b) :=
  let P := pullback (arrowTargetEvalAmbient α g hg₁) b
  let Φ := (simplicialUndercategoryHomEquiv (sectionArrow α) P
    (pullback.fst (arrowTargetEvalAmbient α g hg₁) b ≫ pullback.fst _ _)).val
  have hΦ_inl : simplicialJoinInl ArrowShape.{u} P ≫ Φ = sectionArrow α :=
    (simplicialUndercategoryHomEquiv (sectionArrow α) P _).property
  have hΦ_inr : simplicialJoinInr ArrowShape.{u} P ≫ Φ = SSet.const g := by
    rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.comp_const]
  have hΦ_ev : Φ ≫ arrowEndpoint C 1 =
      simplicialJoinBifunctor.map (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from P) ≫
        baseTriangleOfVertex b := by
    have hcond : pullback.fst (arrowTargetEvalAmbient α g hg₁) b ≫
        arrowTargetEvalAmbient α g hg₁ =
        stdSimplex.isTerminalObj₀.from P ≫ b := by
      rw [pullback.condition]
      exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h1 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv (SSet.const S : ArrowShape.{u} ⟶ C) P
      (k ≫ pullback.fst _ _)).val) hcond
    have hfst_amb : arrowTargetEvalAmbient α g hg₁ ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ simplicialUndercategoryChange (sectionArrow α) (𝟙 ArrowShape.{u})
          (arrowEndpoint C 1) (by rw [Category.id_comp, sectionArrow_arrowEndpoint_one]) :=
      simplicialUndercategoryFiberChange_fst _ _ _ _ _ _
    rw [Category.assoc, hfst_amb, ← Category.assoc _ (pullback.fst _ _),
      simplicialUndercategoryHomEquiv_change, Category.assoc (stdSimplex.isTerminalObj₀.from P)] at h1
    conv_rhs at h1 => rw [simplicialUndercategoryHomEquiv_naturality]
    simpa only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Φ,
      baseTriangleOfVertex] using h1
  let Ψ : simplicialJoin ArrowShape.{u} P ⟶ trianglePullback b :=
    pullback.lift Φ (simplicialJoinBifunctor.map (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from P))
      hΦ_ev
  pullback.lift
    ((simplicialUndercategoryHomEquiv (sectionInTriangle α b) P).symm ⟨Ψ, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hΦ_inl, sectionInTriangle, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, simplicialJoinInl_naturality, Category.id_comp,
          sectionInTriangle, pullback.lift_snd]⟩)
    (stdSimplex.isTerminalObj₀.from P)
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hΦ_inr, Category.assoc, targetInTriangle,
          pullback.lift_fst, SSet.comp_const]
      · rw [Category.assoc, pullback.lift_snd, simplicialJoinInr_naturality, Category.assoc,
          targetInTriangle, pullback.lift_snd])

/-- Inverse map of `fiberAmbientIso`. -/
private def fiberAmbientInvFun
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    CompositionSpace (sectionInTriangle α b) (targetInTriangle g hg₁ b) ⟶
      pullback (arrowTargetEvalAmbient α g hg₁) b :=
  let Q := CompositionSpace (sectionInTriangle α b) (targetInTriangle g hg₁ b)
  let Ψ := (simplicialUndercategoryHomEquiv (sectionInTriangle α b) Q (pullback.fst _ _)).val
  have hΨ_inl : simplicialJoinInl ArrowShape.{u} Q ≫ Ψ = sectionInTriangle α b :=
    (simplicialUndercategoryHomEquiv (sectionInTriangle α b) Q _).property
  have hΨ_inr : simplicialJoinInr ArrowShape.{u} Q ≫ Ψ =
      stdSimplex.isTerminalObj₀.from Q ≫ targetInTriangle g hg₁ b := by
    rw [← simplicialUndercategoryProjection_homEquiv, pullback.condition]
    exact congrArg (· ≫ targetInTriangle g hg₁ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hΨ_snd : Ψ ≫ pullback.snd _ _ =
      simplicialJoinBifunctor.map (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from Q) := by
    apply (cancel_mono arrowTriangleIso.hom).1
    apply hom_eq_of_inl_inr_stdSimplex
    · rw [← Category.assoc, ← Category.assoc, hΨ_inl, sectionInTriangle, pullback.lift_snd,
        simplicialJoinInl_naturality_assoc, Category.id_comp]
    · rw [← Category.assoc, ← Category.assoc, hΨ_inr, Category.assoc, Category.assoc,
        targetInTriangle, pullback.lift_snd_assoc, simplicialJoinInr_naturality_assoc]
  let z : Q ⟶ arrowMappingAmbient α g :=
    pullback.lift
      ((simplicialUndercategoryHomEquiv (sectionArrow α) Q).symm
        ⟨Ψ ≫ pullback.fst _ _, by
          rw [← Category.assoc, hΨ_inl, sectionInTriangle, pullback.lift_fst]⟩)
      (stdSimplex.isTerminalObj₀.from Q)
      (by
        rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
          ← Category.assoc, hΨ_inr, Category.assoc, targetInTriangle, pullback.lift_fst,
          SSet.comp_const])
  pullback.lift z (stdSimplex.isTerminalObj₀.from Q) (by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (SSet.const S : ArrowShape.{u} ⟶ C) Q).injective
      apply Subtype.ext
      dsimp only [arrowTargetEvalAmbient, z]
      rw [Category.assoc, simplicialUndercategoryFiberChange_fst,
        ← Category.assoc, simplicialUndercategoryHomEquiv_change, pullback.lift_fst,
        Equiv.apply_symm_apply, Category.assoc (stdSimplex.isTerminalObj₀.from Q),
        simplicialUndercategoryHomEquiv_naturality, Category.assoc, pullback.condition,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, hΨ_snd]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem fiberAmbientToFun_fst
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _
      (fiberAmbientToFun α g hg₁ b ≫ pullback.fst _ _)).val ≫ pullback.fst _ _ =
      (simplicialUndercategoryHomEquiv (sectionArrow α) _
        (pullback.fst (arrowTargetEvalAmbient α g hg₁) b ≫ pullback.fst _ _)).val := by
  dsimp only [fiberAmbientToFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_fst]

private theorem fiberAmbientToFun_snd
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _
      (fiberAmbientToFun α g hg₁ b ≫ pullback.fst _ _)).val ≫ pullback.snd _ _ =
      simplicialJoinBifunctor.map (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from _) := by
  dsimp only [fiberAmbientToFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_snd]

private theorem fiberAmbientInvFun_fst
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (sectionArrow α) _
      (fiberAmbientInvFun α g hg₁ b ≫ pullback.fst _ _ ≫ pullback.fst _ _)).val =
      (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _ (pullback.fst _ _)).val ≫
        pullback.fst _ _ := by
  dsimp only [fiberAmbientInvFun]
  rw [pullback.lift_fst_assoc, pullback.lift_fst, Equiv.apply_symm_apply]

/-- Strict fiber isomorphism `pullback ψ' b ≅ CompositionSpace α_β g_β` in `trianglePullback b`. -/
def fiberAmbientIso
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    pullback (arrowTargetEvalAmbient α g hg₁) b ≅
      CompositionSpace (sectionInTriangle α b) (targetInTriangle g hg₁ b) where
  hom := fiberAmbientToFun α g hg₁ b
  inv := fiberAmbientInvFun α g hg₁ b
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply (simplicialUndercategoryHomEquiv (sectionArrow α) _).injective
        apply Subtype.ext
        rw [Category.assoc, Category.assoc, Category.id_comp,
          simplicialUndercategoryHomEquiv_naturality, fiberAmbientInvFun_fst, ← Category.assoc,
          ← simplicialUndercategoryHomEquiv_naturality, fiberAmbientToFun_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _).injective
      apply Subtype.ext
      rw [Category.assoc, Category.id_comp, simplicialUndercategoryHomEquiv_naturality]
      apply pullback.hom_ext
      · rw [Category.assoc, fiberAmbientToFun_fst, ← simplicialUndercategoryHomEquiv_naturality,
          fiberAmbientInvFun_fst]
      · rw [Category.assoc, fiberAmbientToFun_snd, ← CategoryTheory.Functor.map_comp]
        have hpair : (𝟙 ArrowShape.{u} ×ₘ fiberAmbientInvFun α g hg₁ b) ≫
            (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from _) =
            (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from _) := by
          apply CategoryTheory.Prod.hom_ext
          · exact Category.id_comp _
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hpair]
        apply (cancel_mono arrowTriangleIso.hom).1
        apply hom_eq_of_inl_inr_stdSimplex
        · rw [simplicialJoinInl_naturality_assoc, Category.id_comp, ← Category.assoc,
            ← Category.assoc, (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _ _).property,
            sectionInTriangle, pullback.lift_snd]
        · rw [simplicialJoinInr_naturality_assoc, ← Category.assoc, ← Category.assoc,
            ← Category.assoc (simplicialJoinInr _ _), ← simplicialUndercategoryProjection_homEquiv,
            pullback.condition, Category.assoc, targetInTriangle, Category.assoc (pullback.snd _ _),
            pullback.lift_snd, Category.assoc]
          exact congrArg (· ≫ simplicialJoinInr _ _ ≫ arrowTriangleIso.hom)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Forward map of `fiberBaseIso`. -/
private def fiberBaseToFun
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    pullback (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y) ⟶
      simplicialUndercategoryFiber (sourcePoint ≫ sectionInTriangle α b)
        (targetInTriangle g hg₁ b) :=
  let P := pullback (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y)
  let Φ := (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionArrow α) P
    (pullback.fst (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y) ≫ pullback.fst _ _)).val
  have hΦ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) P ≫ Φ = sourcePoint ≫ sectionArrow α :=
    (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionArrow α) P _).property
  have hΦ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) P ≫ Φ = SSet.const g := by
    rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.comp_const]
  have hΦ_ev : Φ ≫ arrowEndpoint C 1 =
      simplicialJoinBifunctor.map (sourcePoint ×ₘ stdSimplex.isTerminalObj₀.from P) ≫
        baseTriangleOfVertex b := by
    have hcond : pullback.fst (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y) ≫
        arrowTargetEvalBase α g hg₁ =
        stdSimplex.isTerminalObj₀.from P ≫ b ≫ baseIdRestriction S Y := by
      rw [pullback.condition]
      exact congrArg (· ≫ b ≫ baseIdRestriction S Y) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have h1 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv
      (sourcePoint ≫ (SSet.const S : ArrowShape.{u} ⟶ C)) P (k ≫ pullback.fst _ _)).val) hcond
    have hfst_base : arrowTargetEvalBase α g hg₁ ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ simplicialUndercategoryChange (sourcePoint ≫ sectionArrow α)
          (𝟙 (Δ[0] : SSet.{u})) (arrowEndpoint C 1)
          (by rw [Category.id_comp, Category.assoc, sectionArrow_arrowEndpoint_one]) :=
      simplicialUndercategoryFiberChange_fst _ _ _ _ _ _
    have hfst_id : baseIdRestriction S Y ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ simplicialUndercategoryChange (r := sourcePoint ≫ (SSet.const S : ArrowShape.{u} ⟶ C))
          (SSet.const S : ArrowShape.{u} ⟶ C) sourcePoint (𝟙 C) (by rw [Category.comp_id]) :=
      simplicialUndercategoryFiberChange_fst _ _ _ _ _ (Category.comp_id _)
    rw [Category.assoc, hfst_base, ← Category.assoc _ (pullback.fst _ _),
      simplicialUndercategoryHomEquiv_change,
      Category.assoc (stdSimplex.isTerminalObj₀.from P), Category.assoc b,
      hfst_id, ← Category.assoc b, ← Category.assoc (stdSimplex.isTerminalObj₀.from P),
      simplicialUndercategoryHomEquiv_change,
      simplicialUndercategoryHomEquiv_naturality (SSet.const S : ArrowShape.{u} ⟶ C)
        (stdSimplex.isTerminalObj₀.from P)] at h1
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp] at h1
    have hpair : (sourcePoint ×ₘ 𝟙 P) ≫
        (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from P) =
        (sourcePoint ×ₘ stdSimplex.isTerminalObj₀.from P) := by
      apply CategoryTheory.Prod.hom_ext <;> simp
    rw [hpair] at h1
    exact h1
  let Ψ : simplicialJoin (Δ[0] : SSet.{u}) P ⟶ trianglePullback b :=
    pullback.lift Φ (simplicialJoinBifunctor.map (sourcePoint ×ₘ stdSimplex.isTerminalObj₀.from P))
      hΦ_ev
  pullback.lift
    ((simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) P).symm ⟨Ψ, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hΦ_inl, Category.assoc, sectionInTriangle,
          pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, simplicialJoinInl_naturality, Category.assoc,
          sectionInTriangle, pullback.lift_snd]⟩)
    (stdSimplex.isTerminalObj₀.from P)
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hΦ_inr, Category.assoc, targetInTriangle,
          pullback.lift_fst, SSet.comp_const]
      · rw [Category.assoc, pullback.lift_snd, simplicialJoinInr_naturality, Category.assoc,
          targetInTriangle, pullback.lift_snd])

/-- Inverse map of `fiberBaseIso`. -/
private def fiberBaseInvFun
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialUndercategoryFiber (sourcePoint ≫ sectionInTriangle α b)
        (targetInTriangle g hg₁ b) ⟶
      pullback (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y) :=
  let Q := simplicialUndercategoryFiber (sourcePoint ≫ sectionInTriangle α b)
    (targetInTriangle g hg₁ b)
  let Ψ := (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) Q
    (pullback.fst _ _)).val
  have hΨ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Q ≫ Ψ =
      sourcePoint ≫ sectionInTriangle α b :=
    (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) Q _).property
  have hΨ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) Q ≫ Ψ =
      stdSimplex.isTerminalObj₀.from Q ≫ targetInTriangle g hg₁ b := by
    rw [← simplicialUndercategoryProjection_homEquiv, pullback.condition]
    exact congrArg (· ≫ targetInTriangle g hg₁ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hΨ_snd : Ψ ≫ pullback.snd _ _ =
      simplicialJoinBifunctor.map (sourcePoint ×ₘ stdSimplex.isTerminalObj₀.from Q) := by
    apply (cancel_mono arrowTriangleIso.hom).1
    apply hom_eq_of_inl_inr_stdSimplex
    · rw [← Category.assoc, ← Category.assoc, hΨ_inl, Category.assoc, Category.assoc,
        sectionInTriangle, pullback.lift_snd_assoc, simplicialJoinInl_naturality_assoc]
    · rw [← Category.assoc, ← Category.assoc, hΨ_inr, Category.assoc, Category.assoc,
        targetInTriangle, pullback.lift_snd_assoc, simplicialJoinInr_naturality_assoc]
  let z : Q ⟶ arrowMappingBase α g :=
    pullback.lift
      ((simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionArrow α) Q).symm
        ⟨Ψ ≫ pullback.fst _ _, by
          rw [← Category.assoc, hΨ_inl, Category.assoc, sectionInTriangle, pullback.lift_fst]⟩)
      (stdSimplex.isTerminalObj₀.from Q)
      (by
        rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
          ← Category.assoc, hΨ_inr, Category.assoc, targetInTriangle, pullback.lift_fst,
          SSet.comp_const])
  pullback.lift z (stdSimplex.isTerminalObj₀.from Q) (by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv
        (sourcePoint ≫ (SSet.const S : ArrowShape.{u} ⟶ C)) Q).injective
      apply Subtype.ext
      dsimp only [arrowTargetEvalBase, baseIdRestriction, z]
      rw [Category.assoc, simplicialUndercategoryFiberChange_fst,
        ← Category.assoc, simplicialUndercategoryHomEquiv_change, pullback.lift_fst,
        Equiv.apply_symm_apply, Category.assoc (stdSimplex.isTerminalObj₀.from Q),
        Category.assoc b, simplicialUndercategoryFiberRestrict,
        simplicialUndercategoryFiberChange_fst, ← Category.assoc b,
        simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_change,
        Category.assoc, pullback.condition, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id, ← Category.assoc, hΨ_snd,
        ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp]
      have hpair : (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Q) ≫
          (sourcePoint ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          (sourcePoint ×ₘ stdSimplex.isTerminalObj₀.from Q) := by
        apply CategoryTheory.Prod.hom_ext <;> simp
      rw [hpair]; rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem fiberBaseToFun_fst
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) _
      (fiberBaseToFun α g hg₁ b ≫ pullback.fst _ _)).val ≫ pullback.fst _ _ =
      (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionArrow α) _
        (pullback.fst (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y) ≫
          pullback.fst _ _)).val := by
  dsimp only [fiberBaseToFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply]
  exact pullback.lift_fst _ _ _

private theorem fiberBaseToFun_snd
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) _
      (fiberBaseToFun α g hg₁ b ≫ pullback.fst _ _)).val ≫ pullback.snd _ _ =
      simplicialJoinBifunctor.map (sourcePoint ×ₘ stdSimplex.isTerminalObj₀.from _) := by
  dsimp only [fiberBaseToFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply]
  exact pullback.lift_snd _ _ _

private theorem fiberBaseInvFun_fst
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionArrow α) _
      (fiberBaseInvFun α g hg₁ b ≫ pullback.fst _ _ ≫ pullback.fst _ _)).val =
      (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) _
        (pullback.fst _ _)).val ≫ pullback.fst _ _ := by
  dsimp only [fiberBaseInvFun]
  rw [pullback.lift_fst_assoc, pullback.lift_fst, Equiv.apply_symm_apply]

/-- Strict fiber isomorphism `pullback ψ (b ≫ q) ≅ simplicialUndercategoryFiber (sourcePoint ≫ α_β) g_β`
in `trianglePullback b`. -/
def fiberBaseIso
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    pullback (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y) ≅
      simplicialUndercategoryFiber (sourcePoint ≫ sectionInTriangle α b)
        (targetInTriangle g hg₁ b) where
  hom := fiberBaseToFun α g hg₁ b
  inv := fiberBaseInvFun α g hg₁ b
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionArrow α) _).injective
        apply Subtype.ext
        rw [Category.assoc, Category.assoc, Category.id_comp,
          simplicialUndercategoryHomEquiv_naturality, fiberBaseInvFun_fst, ← Category.assoc,
          ← simplicialUndercategoryHomEquiv_naturality, fiberBaseToFun_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) _).injective
      apply Subtype.ext
      rw [Category.assoc, Category.id_comp, simplicialUndercategoryHomEquiv_naturality]
      apply pullback.hom_ext
      · rw [Category.assoc, fiberBaseToFun_fst, ← simplicialUndercategoryHomEquiv_naturality,
          fiberBaseInvFun_fst]
      · rw [Category.assoc, fiberBaseToFun_snd, ← CategoryTheory.Functor.map_comp]
        have hpair : (𝟙 (Δ[0] : SSet.{u}) ×ₘ fiberBaseInvFun α g hg₁ b) ≫
            (sourcePoint ×ₘ stdSimplex.isTerminalObj₀.from _) =
            (sourcePoint ×ₘ stdSimplex.isTerminalObj₀.from _) := by
          apply CategoryTheory.Prod.hom_ext
          · exact Category.id_comp _
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hpair]
        apply (cancel_mono arrowTriangleIso.hom).1
        apply hom_eq_of_inl_inr_stdSimplex
        · rw [simplicialJoinInl_naturality_assoc, ← Category.assoc, ← Category.assoc,
            ← Category.assoc (simplicialJoinInl _ _),
            (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) _ _).property,
            Category.assoc, sectionInTriangle, Category.assoc sourcePoint, pullback.lift_snd,
            Category.assoc]
        · rw [simplicialJoinInr_naturality_assoc, ← Category.assoc, ← Category.assoc,
            ← Category.assoc (simplicialJoinInr _ _), ← simplicialUndercategoryProjection_homEquiv,
            pullback.condition, Category.assoc, targetInTriangle, Category.assoc (pullback.snd _ _),
            pullback.lift_snd, Category.assoc]
          exact congrArg (· ≫ simplicialJoinInr _ _ ≫ arrowTriangleIso.hom)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The strict fiber isomorphisms `fiberAmbientIso` and `fiberBaseIso` commute strictly with
`arrowPrecompositionMap` and `simplicialUndercategoryFiberRestrict`. -/
theorem fiberAmbientIso_comp_restrict
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (fiberAmbientIso α g hg₁ b).hom ≫
        simplicialUndercategoryFiberRestrict (sectionInTriangle α b) sourcePoint
          (targetInTriangle g hg₁ b) =
      pullback.lift (pullback.fst (arrowTargetEvalAmbient α g hg₁) b ≫ arrowPrecompositionMap α g)
        (pullback.snd (arrowTargetEvalAmbient α g hg₁) b)
        (by
          rw [Category.assoc, arrowPrecompositionMap_comp_arrowTargetEvalBase,
            ← Category.assoc, pullback.condition, Category.assoc]) ≫
        (fiberBaseIso α g hg₁ b).hom := by
  let P := pullback (arrowTargetEvalAmbient α g hg₁) b
  apply pullback.hom_ext
  · apply (simplicialUndercategoryHomEquiv (sourcePoint ≫ sectionInTriangle α b) P).injective
    apply Subtype.ext
    rw [Category.assoc, simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_fst,
      ← Category.assoc, simplicialUndercategoryHomEquiv_change, Category.comp_id, Category.assoc]
    dsimp only [fiberAmbientIso, fiberBaseIso]
    apply pullback.hom_ext
    · rw [Category.assoc, fiberAmbientToFun_fst]
      conv_rhs => rw [simplicialUndercategoryHomEquiv_naturality, Category.assoc,
        fiberBaseToFun_fst, ← simplicialUndercategoryHomEquiv_naturality, pullback.lift_fst_assoc]
      dsimp only [arrowPrecompositionMap]
      rw [simplicialUndercategoryFiberRestrict, Category.assoc,
        simplicialUndercategoryFiberChange_fst, ← Category.assoc,
        simplicialUndercategoryHomEquiv_change, Category.comp_id]
    · rw [Category.assoc, fiberAmbientToFun_snd]
      conv_rhs => rw [simplicialUndercategoryHomEquiv_naturality, Category.assoc,
        fiberBaseToFun_snd]
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      exact congrArg simplicialJoinBifunctor.map
        (CategoryTheory.Prod.hom_ext (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Pullback of `trianglePullback b` to `ArrowShape` embeds `C_{/S} ⊗ ArrowShape` into
`trianglePullback b` via `overcategoryArrow (SSet.const S)`. -/
@[expose] def sliceArrowToTriangle (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C) ⊗ ArrowShape.{u} ⟶
      trianglePullback b :=
  pullback.lift (fst _ _ ≫ overcategoryArrow (SSet.const S))
    (snd _ _ ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}))
    (by
      rw [Category.assoc, overcategoryArrow_arrowEndpoint_one, Category.assoc,
        baseTriangleOfVertex_inl, SSet.comp_const, SSet.comp_const])

/-- Order map `⦋2⦌ ⟶ ⦋1⦌` sending `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`. -/
private def collapseArrowOrd : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun j : Fin 3 ↦ if j = 0 then 0 else 1
      monotone' := fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all }

/-- Collapse `ArrowShape ⋆ Δ[0] ⟶ ArrowShape` sending `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`. -/
private def collapseArrowTriangle :
    simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u} :=
  arrowTriangleIso.hom ≫ stdSimplex.map collapseArrowOrd ≫ arrowShapeIso.inv

@[reassoc]
private theorem simplicialJoinInl_collapseArrowTriangle :
    simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) ≫ collapseArrowTriangle = 𝟙 ArrowShape.{u} := by
  apply (cancel_mono arrowShapeIso.hom).1
  rw [Category.id_comp, Category.assoc]
  dsimp only [collapseArrowTriangle, arrowTriangleIso]
  rw [Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    simplicialJoinInl_naturality_assoc, simplicialJoinStdIso_inl_assoc, ← stdSimplex.map_comp]
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ collapseArrowOrd = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  rw [h, CategoryTheory.Functor.map_id, Category.comp_id]

@[reassoc]
private theorem simplicialJoinInr_collapseArrowTriangle :
    simplicialJoinInr ArrowShape.{u} (Δ[0] : SSet.{u}) ≫ collapseArrowTriangle = targetPoint := by
  apply (cancel_mono arrowShapeIso.hom).1
  rw [Category.assoc, targetPoint_arrowShapeIso]
  dsimp only [collapseArrowTriangle, arrowTriangleIso]
  rw [Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    simplicialJoinInr_naturality_assoc, Category.id_comp,
    simplicialJoinStdIso_inr_assoc, ← stdSimplex.map_comp]
  have h : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ collapseArrowOrd =
      SimplexCategory.δ (0 : Fin 2) := by
    apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  rw [h]; rfl

/-- The fixed-target arrow fiber `Fun(Δ¹, C) ×_C {S}` over `S`. -/
private abbrev fixedTargetFiber (S : C _⦋0⦌) : SSet.{u} :=
  pullback (arrowEndpoint C 1) (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)

private theorem quasicategory_fixedTargetFiber [C.Quasicategory] (S : C _⦋0⦌) :
    (fixedTargetFiber S).Quasicategory := by
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let hInner : InnerFibration (pullback.snd (arrowEndpoint C 1) (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) :=
    (SSet.innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((SSet.innerFibration_iff _).1 inferInstance))
  exact @SSet.quasicategory_of_innerFibration _ (Δ[0] : SSet.{u}) _ hInner inferInstance

/-- Embed `fixedTargetFiber S ⊗ ArrowShape` into `trianglePullback b` over `0 → 1`. -/
private def fixedTargetArrowToTriangle (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    fixedTargetFiber S ⊗ ArrowShape.{u} ⟶ trianglePullback b :=
  pullback.lift (fst _ _ ≫ pullback.fst (arrowEndpoint C 1) (SSet.const S))
    (snd _ _ ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}))
    (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const,
        Category.assoc, baseTriangleOfVertex_inl, SSet.comp_const])

/-- Forward map of `fixedTargetToTriangleCompositionIso`. -/
private def fixedTargetToTriangleCompositionToFun
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    CompositionSpace (α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S))
        (SSet.const ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) g')) ⟶
      CompositionSpace (sectionInTriangle α b) (sliceVertexInTriangle g' b) :=
  let iS := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let αf := α ≫ iS
  let g'f := iS.app (op ⦋0⦌) g'
  let P := CompositionSpace αf (SSet.const g'f)
  have hg'f : (SSet.const g'f : P ⟶ fixedTargetFiber S) ≫ pullback.fst (arrowEndpoint C 1) (SSet.const S) =
      SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g') := by
    rw [SSet.const_comp]; rfl
  let Φ := (simplicialUndercategoryHomEquiv αf P (pullback.fst _ _)).val
  have hΦ_inl : simplicialJoinInl ArrowShape.{u} P ≫ Φ = αf :=
    (simplicialUndercategoryHomEquiv αf P _).property
  have hΦ_inr : simplicialJoinInr ArrowShape.{u} P ≫ Φ = SSet.const g'f := by
    rw [← simplicialUndercategoryProjection_homEquiv, pullback.condition, SSet.comp_const]
  let timeMap : simplicialJoin ArrowShape.{u} P ⟶ simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.map (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from P) ≫
      collapseArrowTriangle ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u})
  let Ψ : simplicialJoin ArrowShape.{u} P ⟶ trianglePullback b :=
    pullback.lift (Φ ≫ pullback.fst (arrowEndpoint C 1) (SSet.const S)) timeMap (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      dsimp only [timeMap]
      rw [Category.assoc, Category.assoc, baseTriangleOfVertex_inl, SSet.comp_const,
        SSet.comp_const])
  pullback.lift
    ((simplicialUndercategoryHomEquiv (sectionInTriangle α b) P).symm ⟨Ψ, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hΦ_inl, sectionInTriangle,
          pullback.lift_fst]
        dsimp only [αf, iS, sectionArrow, overcategoryArrow]
        rw [Category.assoc]
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [timeMap]
        rw [simplicialJoinInl_naturality_assoc, Category.id_comp,
          simplicialJoinInl_collapseArrowTriangle_assoc, sectionInTriangle, pullback.lift_snd]⟩)
    (stdSimplex.isTerminalObj₀.from P)
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hΦ_inr, hg'f,
          Category.assoc, sliceVertexInTriangle, pullback.lift_fst, SSet.comp_const]
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [timeMap]
        rw [simplicialJoinInr_naturality_assoc,
          simplicialJoinInr_collapseArrowTriangle_assoc, Category.assoc,
          sliceVertexInTriangle, pullback.lift_snd])

/-- Inverse map of `fixedTargetToTriangleCompositionIso`. -/
private def fixedTargetToTriangleCompositionInvFun
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    CompositionSpace (sectionInTriangle α b) (sliceVertexInTriangle g' b) ⟶
      CompositionSpace (α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S))
        (SSet.const ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) g')) :=
  let iS := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let αf := α ≫ iS
  let g'f := iS.app (op ⦋0⦌) g'
  let Q := CompositionSpace (sectionInTriangle α b) (sliceVertexInTriangle g' b)
  have hg'f : (SSet.const g'f : (Δ[0] : SSet.{u}) ⟶ fixedTargetFiber S) ≫
      pullback.fst (arrowEndpoint C 1) (SSet.const S) =
      SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g') := by
    rw [SSet.const_comp]; rfl
  let Ψ := (simplicialUndercategoryHomEquiv (sectionInTriangle α b) Q (pullback.fst _ _)).val
  have hΨ_inl : simplicialJoinInl ArrowShape.{u} Q ≫ Ψ = sectionInTriangle α b :=
    (simplicialUndercategoryHomEquiv (sectionInTriangle α b) Q _).property
  have hΨ_inr : simplicialJoinInr ArrowShape.{u} Q ≫ Ψ =
      stdSimplex.isTerminalObj₀.from Q ≫ sliceVertexInTriangle g' b := by
    rw [← simplicialUndercategoryProjection_homEquiv, pullback.condition]
    exact congrArg (· ≫ sliceVertexInTriangle g' b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hΨ_snd : Ψ ≫ pullback.snd _ _ =
      simplicialJoinBifunctor.map (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from Q) ≫
        collapseArrowTriangle ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) := by
    apply (cancel_mono arrowTriangleIso.hom).1
    apply hom_eq_of_inl_inr_stdSimplex
    · rw [← Category.assoc, ← Category.assoc, hΨ_inl, sectionInTriangle, pullback.lift_snd,
        Category.assoc, Category.assoc, simplicialJoinInl_naturality_assoc, Category.id_comp,
        simplicialJoinInl_collapseArrowTriangle_assoc]
    · conv_lhs =>
        rw [← Category.assoc, ← Category.assoc, hΨ_inr, Category.assoc, Category.assoc,
          sliceVertexInTriangle, pullback.lift_snd_assoc]
      conv_rhs =>
        rw [Category.assoc, Category.assoc, simplicialJoinInr_naturality_assoc,
          simplicialJoinInr_collapseArrowTriangle_assoc]
      rw [Category.assoc]
  let Φ : simplicialJoin ArrowShape.{u} Q ⟶ fixedTargetFiber S :=
    pullback.lift (Ψ ≫ pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hΨ_snd, Category.assoc,
        Category.assoc, baseTriangleOfVertex_inl, SSet.comp_const, SSet.comp_const,
        SSet.comp_const])
  pullback.lift
    ((simplicialUndercategoryHomEquiv αf Q).symm ⟨Φ, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hΨ_inl, sectionInTriangle,
          pullback.lift_fst]
        dsimp only [αf, iS, sectionArrow, overcategoryArrow]
        rw [Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (stdSimplex.isTerminalObj₀.from Q)
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · have hslice_fst : sliceVertexInTriangle g' b ≫ pullback.fst _ _ =
            SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g') :=
          pullback.lift_fst _ _ _
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hΨ_inr, Category.assoc,
          hslice_fst, Category.assoc, hg'f]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem fixedTargetToTriangleCompositionToFun_fst
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _
      (fixedTargetToTriangleCompositionToFun α g' b ≫ pullback.fst _ _)).val ≫ pullback.fst _ _ =
      (simplicialUndercategoryHomEquiv (α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S)) _
        (pullback.fst _ _)).val ≫ pullback.fst (arrowEndpoint C 1) (SSet.const S) := by
  dsimp only [fixedTargetToTriangleCompositionToFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_fst]

private theorem fixedTargetToTriangleCompositionToFun_snd
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _
      (fixedTargetToTriangleCompositionToFun α g' b ≫ pullback.fst _ _)).val ≫ pullback.snd _ _ =
      simplicialJoinBifunctor.map (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from _) ≫
        collapseArrowTriangle ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) := by
  dsimp only [fixedTargetToTriangleCompositionToFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_snd]

private theorem fixedTargetToTriangleCompositionInvFun_fst
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S)) _
      (fixedTargetToTriangleCompositionInvFun α g' b ≫ pullback.fst _ _)).val ≫
        pullback.fst (arrowEndpoint C 1) (SSet.const S) =
      (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _ (pullback.fst _ _)).val ≫
        pullback.fst _ _ := by
  dsimp only [fixedTargetToTriangleCompositionInvFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_fst]

/-- Strict isomorphism identifying `CompositionSpace (α ≫ i_S) (const (i_S g'))` in
`fixedTargetFiber S` with `CompositionSpace α_β g'_1` in `trianglePullback b`. -/
private def fixedTargetToTriangleCompositionIso
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    CompositionSpace (α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S))
        (SSet.const ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) g')) ≅
      CompositionSpace (sectionInTriangle α b) (sliceVertexInTriangle g' b) where
  hom := fixedTargetToTriangleCompositionToFun α g' b
  inv := fixedTargetToTriangleCompositionInvFun α g' b
  hom_inv_id := by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S)) _).injective
      apply Subtype.ext
      rw [Category.assoc, Category.id_comp, simplicialUndercategoryHomEquiv_naturality]
      apply pullback.hom_ext
      · rw [Category.assoc, fixedTargetToTriangleCompositionInvFun_fst, ← Category.assoc,
          ← simplicialUndercategoryHomEquiv_naturality, fixedTargetToTriangleCompositionToFun_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _).injective
      apply Subtype.ext
      rw [Category.assoc, Category.id_comp, simplicialUndercategoryHomEquiv_naturality]
      apply pullback.hom_ext
      · rw [Category.assoc, fixedTargetToTriangleCompositionToFun_fst, ← Category.assoc,
          ← simplicialUndercategoryHomEquiv_naturality, fixedTargetToTriangleCompositionInvFun_fst]
      · rw [Category.assoc, fixedTargetToTriangleCompositionToFun_snd,
          ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp]
        have hpair : (𝟙 ArrowShape.{u} ×ₘ fixedTargetToTriangleCompositionInvFun α g' b) ≫
            (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from _) =
            (𝟙 ArrowShape.{u} ×ₘ stdSimplex.isTerminalObj₀.from _) := by
          apply CategoryTheory.Prod.hom_ext
          · exact Category.id_comp _
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hpair]
        apply (cancel_mono arrowTriangleIso.hom).1
        apply hom_eq_of_inl_inr_stdSimplex
        · rw [Category.assoc, Category.assoc, simplicialJoinInl_naturality_assoc, Category.id_comp,
            simplicialJoinInl_collapseArrowTriangle_assoc, ← Category.assoc, ← Category.assoc,
            (simplicialUndercategoryHomEquiv (sectionInTriangle α b) _ _).property,
            sectionInTriangle, pullback.lift_snd]
        · have hslice_snd : sliceVertexInTriangle g' b ≫ pullback.snd _ _ =
              targetPoint ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) :=
            pullback.lift_snd _ _ _
          conv_lhs =>
            rw [Category.assoc, Category.assoc, simplicialJoinInr_naturality_assoc,
              simplicialJoinInr_collapseArrowTriangle_assoc]
          conv_rhs =>
            rw [← Category.assoc (simplicialJoinInr _ _), ← Category.assoc (simplicialJoinInr _ _),
              ← simplicialUndercategoryProjection_homEquiv, pullback.condition, Category.assoc,
              Category.assoc, ← Category.assoc (sliceVertexInTriangle g' b), hslice_snd,
              Category.assoc]
          exact congrArg (· ≫ targetPoint ≫ simplicialJoinInl _ _ ≫ arrowTriangleIso.hom)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Auxiliary edge map in `ArrowShape ⋆ Δ[0]` from `pt` to `targetPoint` inside `ArrowShape`. -/
private def pointCollapseEdgeMap (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u}) :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶
      simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u}) :=
  simplicialJoinBifunctor.map (pt ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    collapseArrowTriangle ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u})

@[reassoc]
private theorem pointCollapseEdgeMap_inl (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u}) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ pointCollapseEdgeMap pt =
      pt ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) := by
  dsimp only [pointCollapseEdgeMap]
  rw [simplicialJoinInl_naturality_assoc, simplicialJoinInl_collapseArrowTriangle_assoc]

@[reassoc]
private theorem pointCollapseEdgeMap_inr (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u}) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ pointCollapseEdgeMap pt =
      targetPoint ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) := by
  dsimp only [pointCollapseEdgeMap]
  rw [simplicialJoinInr_naturality_assoc, Category.id_comp,
    simplicialJoinInr_collapseArrowTriangle_assoc]

/-- Forward map of `fixedTargetToTrianglePointIso`. -/
private def fixedTargetToTrianglePointToFun
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialUndercategoryFiber (pt ≫ α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S))
        (SSet.const ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) g')) ⟶
      simplicialUndercategoryFiber (pt ≫ sectionInTriangle α b) (sliceVertexInTriangle g' b) :=
  let iS := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let pf := pt ≫ α ≫ iS
  let g'f := iS.app (op ⦋0⦌) g'
  let P := simplicialUndercategoryFiber pf (SSet.const g'f)
  have hg'f : (SSet.const g'f : P ⟶ fixedTargetFiber S) ≫ pullback.fst (arrowEndpoint C 1) (SSet.const S) =
      SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g') := by
    rw [SSet.const_comp]; rfl
  let Φ := (simplicialUndercategoryHomEquiv pf P (pullback.fst _ _)).val
  have hΦ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) P ≫ Φ = pf :=
    (simplicialUndercategoryHomEquiv pf P _).property
  have hΦ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) P ≫ Φ = SSet.const g'f := by
    rw [← simplicialUndercategoryProjection_homEquiv, pullback.condition, SSet.comp_const]
  let timeMap : simplicialJoin (Δ[0] : SSet.{u}) P ⟶ simplicialJoin ArrowShape.{u} (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from P) ≫
      pointCollapseEdgeMap pt
  let Ψ : simplicialJoin (Δ[0] : SSet.{u}) P ⟶ trianglePullback b :=
    pullback.lift (Φ ≫ pullback.fst (arrowEndpoint C 1) (SSet.const S)) timeMap (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      dsimp only [timeMap, pointCollapseEdgeMap]
      rw [Category.assoc, Category.assoc, Category.assoc, baseTriangleOfVertex_inl,
        SSet.comp_const, SSet.comp_const, SSet.comp_const])
  pullback.lift
    ((simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) P).symm ⟨Ψ, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc (simplicialJoinInl _ _), hΦ_inl,
          Category.assoc, sectionInTriangle, Category.assoc pt, pullback.lift_fst]
        dsimp only [pf, iS, sectionArrow, overcategoryArrow]
        rw [Category.assoc]
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [timeMap]
        rw [simplicialJoinInl_naturality_assoc, Category.id_comp,
          pointCollapseEdgeMap_inl, Category.assoc, sectionInTriangle, pullback.lift_snd]⟩)
    (stdSimplex.isTerminalObj₀.from P)
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc (simplicialJoinInr _ _), hΦ_inr,
          hg'f, Category.assoc, sliceVertexInTriangle, pullback.lift_fst, SSet.comp_const]
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [timeMap]
        rw [simplicialJoinInr_naturality_assoc, pointCollapseEdgeMap_inr,
          Category.assoc, sliceVertexInTriangle, pullback.lift_snd])

/-- Inverse map of `fixedTargetToTrianglePointIso`. -/
private def fixedTargetToTrianglePointInvFun
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialUndercategoryFiber (pt ≫ sectionInTriangle α b) (sliceVertexInTriangle g' b) ⟶
      simplicialUndercategoryFiber (pt ≫ α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S))
        (SSet.const ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) g')) :=
  let iS := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let pf := pt ≫ α ≫ iS
  let g'f := iS.app (op ⦋0⦌) g'
  let Q := simplicialUndercategoryFiber (pt ≫ sectionInTriangle α b) (sliceVertexInTriangle g' b)
  have hg'f : (SSet.const g'f : (Δ[0] : SSet.{u}) ⟶ fixedTargetFiber S) ≫
      pullback.fst (arrowEndpoint C 1) (SSet.const S) =
      SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g') := by
    rw [SSet.const_comp]; rfl
  let Ψ := (simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) Q (pullback.fst _ _)).val
  have hΨ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Q ≫ Ψ = pt ≫ sectionInTriangle α b :=
    (simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) Q _).property
  have hΨ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) Q ≫ Ψ =
      stdSimplex.isTerminalObj₀.from Q ≫ sliceVertexInTriangle g' b := by
    rw [← simplicialUndercategoryProjection_homEquiv, pullback.condition]
    exact congrArg (· ≫ sliceVertexInTriangle g' b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hΨ_snd : Ψ ≫ pullback.snd _ _ =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Q) ≫
        pointCollapseEdgeMap pt := by
    apply (cancel_mono arrowTriangleIso.hom).1
    apply hom_eq_of_inl_inr_stdSimplex
    · rw [← Category.assoc, ← Category.assoc, hΨ_inl, Category.assoc, Category.assoc,
        sectionInTriangle, pullback.lift_snd_assoc, Category.assoc,
        simplicialJoinInl_naturality_assoc, Category.id_comp, pointCollapseEdgeMap_inl_assoc]
    · rw [← Category.assoc, ← Category.assoc, hΨ_inr, Category.assoc, Category.assoc,
        sliceVertexInTriangle, pullback.lift_snd_assoc, Category.assoc, Category.assoc,
        simplicialJoinInr_naturality_assoc, pointCollapseEdgeMap_inr_assoc]
  let Φ : simplicialJoin (Δ[0] : SSet.{u}) Q ⟶ fixedTargetFiber S :=
    pullback.lift (Ψ ≫ pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hΨ_snd]
      dsimp only [pointCollapseEdgeMap]
      rw [Category.assoc, Category.assoc, Category.assoc, baseTriangleOfVertex_inl,
        SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const])
  pullback.lift
    ((simplicialUndercategoryHomEquiv pf Q).symm ⟨Φ, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hΨ_inl, Category.assoc,
          sectionInTriangle, pullback.lift_fst]
        dsimp only [pf, iS, sectionArrow, overcategoryArrow]
        rw [Category.assoc, Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (stdSimplex.isTerminalObj₀.from Q)
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · have hslice_fst : sliceVertexInTriangle g' b ≫ pullback.fst _ _ =
            SSet.const ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g') :=
          pullback.lift_fst _ _ _
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hΨ_inr, Category.assoc,
          hslice_fst, Category.assoc, hg'f]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem fixedTargetToTrianglePointToFun_fst
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) _
      (fixedTargetToTrianglePointToFun α pt g' b ≫ pullback.fst _ _)).val ≫ pullback.fst _ _ =
      (simplicialUndercategoryHomEquiv (pt ≫ α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S)) _
        (pullback.fst _ _)).val ≫ pullback.fst (arrowEndpoint C 1) (SSet.const S) := by
  dsimp only [fixedTargetToTrianglePointToFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_fst]

private theorem fixedTargetToTrianglePointToFun_snd
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) _
      (fixedTargetToTrianglePointToFun α pt g' b ≫ pullback.fst _ _)).val ≫ pullback.snd _ _ =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from _) ≫
        pointCollapseEdgeMap pt := by
  dsimp only [fixedTargetToTrianglePointToFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_snd]

private theorem fixedTargetToTrianglePointInvFun_fst
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    (simplicialUndercategoryHomEquiv (pt ≫ α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S)) _
      (fixedTargetToTrianglePointInvFun α pt g' b ≫ pullback.fst _ _)).val ≫
        pullback.fst (arrowEndpoint C 1) (SSet.const S) =
      (simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) _ (pullback.fst _ _)).val ≫
        pullback.fst _ _ := by
  dsimp only [fixedTargetToTrianglePointInvFun]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_fst]

/-- Strict isomorphism identifying `simplicialUndercategoryFiber (p ≫ i_S) (const (i_S g'))` in
`fixedTargetFiber S` with `simplicialUndercategoryFiber (p_tri) g'_1` in `trianglePullback b`,
for `p = sourcePoint ≫ α` or `p = targetPoint ≫ α`. -/
private def fixedTargetToTrianglePointIso
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialUndercategoryFiber (pt ≫ α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S))
        (SSet.const ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) g')) ≅
      simplicialUndercategoryFiber (pt ≫ sectionInTriangle α b) (sliceVertexInTriangle g' b) where
  hom := fixedTargetToTrianglePointToFun α pt g' b
  inv := fixedTargetToTrianglePointInvFun α pt g' b
  hom_inv_id := by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (pt ≫ α ≫ overcategoryToFixedTargetArrowFiber (SSet.const S)) _).injective
      apply Subtype.ext
      rw [Category.assoc, Category.id_comp, simplicialUndercategoryHomEquiv_naturality]
      apply pullback.hom_ext
      · rw [Category.assoc, fixedTargetToTrianglePointInvFun_fst,
          ← Category.assoc (simplicialJoinBifunctor.map _),
          ← simplicialUndercategoryHomEquiv_naturality, fixedTargetToTrianglePointToFun_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) _).injective
      apply Subtype.ext
      rw [Category.assoc, Category.id_comp, simplicialUndercategoryHomEquiv_naturality]
      apply pullback.hom_ext
      · rw [Category.assoc, fixedTargetToTrianglePointToFun_fst,
          ← Category.assoc (simplicialJoinBifunctor.map _),
          ← simplicialUndercategoryHomEquiv_naturality, fixedTargetToTrianglePointInvFun_fst]
      · rw [Category.assoc, fixedTargetToTrianglePointToFun_snd,
          ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp]
        have hpair : (𝟙 (Δ[0] : SSet.{u}) ×ₘ fixedTargetToTrianglePointInvFun α pt g' b) ≫
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from _) =
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from _) := by
          apply CategoryTheory.Prod.hom_ext
          · exact Category.id_comp _
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hpair]
        apply (cancel_mono arrowTriangleIso.hom).1
        apply hom_eq_of_inl_inr_stdSimplex
        · rw [Category.assoc, Category.assoc, simplicialJoinInl_naturality_assoc, Category.id_comp,
            pointCollapseEdgeMap_inl_assoc, ← Category.assoc, ← Category.assoc,
            (simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) _ _).property,
            Category.assoc, Category.assoc, sectionInTriangle, pullback.lift_snd_assoc]
        · have hslice_snd : sliceVertexInTriangle g' b ≫ pullback.snd _ _ =
              targetPoint ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}) :=
            pullback.lift_snd _ _ _
          conv_lhs =>
            rw [Category.assoc (simplicialJoinBifunctor.map _), simplicialJoinInr_naturality_assoc,
              pointCollapseEdgeMap_inr_assoc]
          conv_rhs =>
            rw [← Category.assoc (simplicialJoinInr _ _), ← Category.assoc (simplicialJoinInr _ _),
              ← simplicialUndercategoryProjection_homEquiv, pullback.condition, Category.assoc,
              Category.assoc, ← Category.assoc (sliceVertexInTriangle g' b), hslice_snd,
              Category.assoc]
          exact congrArg (· ≫ targetPoint ≫ simplicialJoinInl _ _ ≫ arrowTriangleIso.hom)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Comparison `CompositionSpace α (const g') ⟶ CompositionSpace α_β g'_1` via the slice-to-fiber
categorical equivalence `overcategoryToFixedTargetArrowFiber` followed by the strict triangle
isomorphism. -/
def sliceToTriangleCompositionMap
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    CompositionSpace α (SSet.const g') ⟶
      CompositionSpace (sectionInTriangle α b) (sliceVertexInTriangle g' b) :=
  simplicialUndercategoryFiberChange α (𝟙 ArrowShape.{u})
      (overcategoryToFixedTargetArrowFiber (SSet.const S)) (Category.id_comp _)
      (SSet.const g') (SSet.const_comp g' _) ≫
    (fixedTargetToTriangleCompositionIso α g' b).hom

/-- Comparison `simplicialUndercategoryFiber (pt ≫ α) (const g') ⟶ simplicialUndercategoryFiber (pt ≫ α_β) g'_1`. -/
def sliceToTrianglePointMap
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    simplicialUndercategoryFiber (pt ≫ α) (SSet.const g') ⟶
      simplicialUndercategoryFiber (pt ≫ sectionInTriangle α b) (sliceVertexInTriangle g' b) :=
  simplicialUndercategoryFiberChange (pt ≫ α) (𝟙 (Δ[0] : SSet.{u}))
      (overcategoryToFixedTargetArrowFiber (SSet.const S)) (by rw [Category.id_comp, Category.assoc])
      (SSet.const g') (SSet.const_comp g' _) ≫
    (fixedTargetToTrianglePointIso α pt g' b).hom

/-- `sliceToTriangleCompositionMap` and `sliceToTrianglePointMap` commute strictly with endpoint
restriction (`sourcePoint` or `targetPoint`). -/
theorem sliceToTriangleCompositionMap_comp_restrict
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    sliceToTriangleCompositionMap α g' b ≫
        simplicialUndercategoryFiberRestrict (sectionInTriangle α b) pt
          (sliceVertexInTriangle g' b) =
      simplicialUndercategoryFiberRestrict α pt (SSet.const g') ≫
        sliceToTrianglePointMap α pt g' b := by
  let iS := overcategoryToFixedTargetArrowFiber (SSet.const S)
  have hMid : (fixedTargetToTriangleCompositionIso α g' b).hom ≫
        simplicialUndercategoryFiberRestrict (sectionInTriangle α b) pt (sliceVertexInTriangle g' b) =
      simplicialUndercategoryFiberRestrict (α ≫ iS) pt (SSet.const (iS.app (op ⦋0⦌) g')) ≫
        (fixedTargetToTrianglePointIso α pt g' b).hom := by
    let P := CompositionSpace (α ≫ iS) (SSet.const (iS.app (op ⦋0⦌) g'))
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (pt ≫ sectionInTriangle α b) P).injective
      apply Subtype.ext
      rw [Category.assoc, simplicialUndercategoryFiberRestrict,
        simplicialUndercategoryFiberChange_fst, ← Category.assoc,
        simplicialUndercategoryHomEquiv_change, Category.comp_id, Category.assoc]
      dsimp only [fixedTargetToTriangleCompositionIso, fixedTargetToTrianglePointIso]
      apply pullback.hom_ext
      · conv_lhs =>
          rw [Category.assoc, fixedTargetToTriangleCompositionToFun_fst]
        conv_rhs =>
          rw [simplicialUndercategoryHomEquiv_naturality,
            Category.assoc, fixedTargetToTrianglePointToFun_fst,
            ← Category.assoc (simplicialJoinBifunctor.map _),
            ← simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryFiberRestrict,
            simplicialUndercategoryFiberChange_fst, simplicialUndercategoryHomEquiv_change,
            Category.comp_id]
        exact (Category.assoc _ _ _).symm
      · conv_lhs =>
          rw [Category.assoc, fixedTargetToTriangleCompositionToFun_snd]
        conv_rhs =>
          rw [simplicialUndercategoryHomEquiv_naturality,
            Category.assoc, fixedTargetToTrianglePointToFun_snd]
        dsimp only [pointCollapseEdgeMap]
        conv_lhs =>
          rw [← Category.assoc (simplicialJoinBifunctor.map _),
            ← CategoryTheory.Functor.map_comp]
        conv_rhs =>
          rw [← Category.assoc (simplicialJoinBifunctor.map _),
            ← CategoryTheory.Functor.map_comp,
            ← Category.assoc (simplicialJoinBifunctor.map _),
            ← CategoryTheory.Functor.map_comp]
        exact congrArg (fun k ↦ simplicialJoinBifunctor.map k ≫
            collapseArrowTriangle ≫ simplicialJoinInl ArrowShape.{u} (Δ[0] : SSet.{u}))
          (CategoryTheory.Prod.hom_ext (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPre : simplicialUndercategoryFiberChange α (𝟙 ArrowShape.{u}) iS (Category.id_comp _)
        (SSet.const g') (SSet.const_comp g' _) ≫
        simplicialUndercategoryFiberRestrict (α ≫ iS) pt (SSet.const (iS.app (op ⦋0⦌) g')) =
      simplicialUndercategoryFiberRestrict α pt (SSet.const g') ≫
        simplicialUndercategoryFiberChange (pt ≫ α) (𝟙 (Δ[0] : SSet.{u})) iS
          (by rw [Category.id_comp, Category.assoc]) (SSet.const g') (SSet.const_comp g' _) := by
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv (pt ≫ α ≫ iS) _).injective
      apply Subtype.ext
      conv_lhs =>
        rw [Category.assoc, simplicialUndercategoryFiberRestrict,
          simplicialUndercategoryFiberChange_fst,
          ← Category.assoc (simplicialUndercategoryFiberChange _ _ _ _ _ _),
          simplicialUndercategoryHomEquiv_change, Category.comp_id,
          simplicialUndercategoryFiberChange_fst, simplicialUndercategoryHomEquiv_change]
      conv_rhs =>
        rw [Category.assoc, simplicialUndercategoryFiberChange_fst,
          ← Category.assoc (simplicialUndercategoryFiberRestrict _ _ _),
          simplicialUndercategoryHomEquiv_change,
          simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_fst,
          simplicialUndercategoryHomEquiv_change, Category.comp_id]
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  dsimp only [sliceToTriangleCompositionMap, sliceToTrianglePointMap]
  rw [Category.assoc, hMid, ← Category.assoc, hPre, Category.assoc]

/-- `sliceToTrianglePointMap` is a simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_sliceToTrianglePointMap [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (pt : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u})
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    HasSimplicialHomotopyInverse (sliceToTrianglePointMap α pt g' b) := by
  let iS := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (fixedTargetFiber S).Quasicategory := quasicategory_fixedTargetFiber S
  have hiS_eq : SimplicialMap.IsCategoricalEquivalence iS :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences iS).2
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const S))
  have hff : SimplicialMap.IsFullyFaithful iS := isFullyFaithful_of_isCategoricalEquivalence hiS_eq
  have hPost : HasSimplicialHomotopyInverse
      (leftMappingSpacePostcomp iS (SSet.yonedaEquiv (pt ≫ α)) g') :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp iS).1
      hff (SSet.yonedaEquiv (pt ≫ α)) g'
  have hFibConst : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberChange
        (r := SSet.const (iS.app (op ⦋0⦌) (SSet.yonedaEquiv (pt ≫ α))))
        (SSet.const (SSet.yonedaEquiv (pt ≫ α)) : (Δ[0] : SSet.{u}) ⟶ _)
        (𝟙 (Δ[0] : SSet.{u})) iS (by rw [Category.id_comp, SSet.const_comp])
        (SSet.const g') (SSet.const_comp g' iS)) :=
    (simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace
      iS (SSet.yonedaEquiv (pt ≫ α)) g').2 hPost
  have hFib : HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberChange (pt ≫ α) (𝟙 (Δ[0] : SSet.{u})) iS
        (by rw [Category.id_comp, Category.assoc]) (SSet.const g') (SSet.const_comp g' iS)) := by
    have key : ∀ (p : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const S))
        (hp : SSet.const (SSet.yonedaEquiv (pt ≫ α)) = p)
        (hpi : 𝟙 (Δ[0] : SSet.{u}) ≫ p ≫ iS = p ≫ iS),
        HasSimplicialHomotopyInverse
          (simplicialUndercategoryFiberChange p (𝟙 (Δ[0] : SSet.{u})) iS hpi
            (SSet.const g') (SSet.const_comp g' iS)) := by
      rintro _ rfl hpi
      have key2 : ∀ (r : (Δ[0] : SSet.{u}) ⟶ fixedTargetFiber S)
          (hr : SSet.const (SSet.yonedaEquiv (pt ≫ α)) ≫ iS = r)
          (hpi' : 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (SSet.yonedaEquiv (pt ≫ α)) ≫ iS = r),
          HasSimplicialHomotopyInverse
            (simplicialUndercategoryFiberChange (r := r)
              (SSet.const (SSet.yonedaEquiv (pt ≫ α)) : (Δ[0] : SSet.{u}) ⟶ _)
              (𝟙 (Δ[0] : SSet.{u})) iS hpi' (SSet.const g') (SSet.const_comp g' iS)) := by
        rintro _ rfl hpi'
        have hr' : (SSet.const (SSet.yonedaEquiv (pt ≫ α)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ iS =
            SSet.const (iS.app (op ⦋0⦌) (SSet.yonedaEquiv (pt ≫ α))) :=
          SSet.const_comp _ iS
        have key3 : ∀ (r' : (Δ[0] : SSet.{u}) ⟶ fixedTargetFiber S)
            (hr'' : r' = SSet.const (iS.app (op ⦋0⦌) (SSet.yonedaEquiv (pt ≫ α))))
            (h1 : 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (SSet.yonedaEquiv (pt ≫ α)) ≫ iS = r'),
            HasSimplicialHomotopyInverse
              (simplicialUndercategoryFiberChange (r := r')
                (SSet.const (SSet.yonedaEquiv (pt ≫ α)) : (Δ[0] : SSet.{u}) ⟶ _)
                (𝟙 (Δ[0] : SSet.{u})) iS h1 (SSet.const g') (SSet.const_comp g' iS)) := by
          rintro _ rfl h1
          exact hFibConst
        exact key3 _ hr' hpi'
      exact key2 _ rfl hpi
    exact key (pt ≫ α) (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const])
      (by rw [Category.id_comp])
  let : (simplicialUndercategoryFiber (pt ≫ α) (SSet.const g')).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  let : (simplicialUndercategoryFiber (pt ≫ α ≫ iS) (SSet.const (iS.app (op ⦋0⦌) g'))).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  let : (trianglePullback b).Quasicategory := quasicategory_trianglePullback b
  let : (simplicialUndercategoryFiber (pt ≫ sectionInTriangle α b) (sliceVertexInTriangle g' b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (by
    rw [sliceToTrianglePointMap, Functor.map_comp]
    have : IsIso (toKanHomotopyCategory.map
      (simplicialUndercategoryFiberChange (pt ≫ α) (𝟙 (Δ[0] : SSet.{u})) iS
        (by rw [Category.id_comp, Category.assoc]) (SSet.const g') (SSet.const_comp g' iS))) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hFib
    infer_instance)

/-- `sliceToTriangleCompositionMap` is a simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_sliceToTriangleCompositionMap [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g' : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y) :
    HasSimplicialHomotopyInverse (sliceToTriangleCompositionMap α g' b) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (trianglePullback b).Quasicategory := quasicategory_trianglePullback b
  let : (CompositionSpace α (SSet.const g')).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  let : (CompositionSpace (sectionInTriangle α b) (sliceVertexInTriangle g' b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  let : (simplicialUndercategoryFiber (targetPoint ≫ α) (SSet.const g')).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  let : (simplicialUndercategoryFiber (targetPoint ≫ sectionInTriangle α b)
      (sliceVertexInTriangle g' b)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  have hsq := sliceToTriangleCompositionMap_comp_restrict α targetPoint g' b
  have h1 : IsIso (toKanHomotopyCategory.map
      (simplicialUndercategoryFiberRestrict α targetPoint (SSet.const g'))) := by
    have htriv := trivialKanFibrations_terminalComparison α (SSet.const g')
    have htriv' : trivialKanFibrations (simplicialUndercategoryFiberRestrict α targetPoint (SSet.const g')) := by
      have he : CategoryTheory.Arrow.mk (simplicialUndercategoryFiberRestrict α targetPoint (SSet.const g')) ≅
          CategoryTheory.Arrow.mk (terminalComparison α (SSet.const g')) :=
        CategoryTheory.Arrow.isoMk (Iso.refl _) (pointFiberIso _ _) (Category.id_comp _).symm
      exact (trivialKanFibrations.arrow_mk_iso_iff he).2 htriv
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations htriv')
  have h2 : IsIso (toKanHomotopyCategory.map
      (simplicialUndercategoryFiberRestrict (sectionInTriangle α b) targetPoint
        (sliceVertexInTriangle g' b))) := by
    have htriv := trivialKanFibrations_terminalComparison (sectionInTriangle α b)
      (sliceVertexInTriangle g' b)
    have htriv' : trivialKanFibrations
        (simplicialUndercategoryFiberRestrict (sectionInTriangle α b) targetPoint
          (sliceVertexInTriangle g' b)) := by
      have he : CategoryTheory.Arrow.mk
            (simplicialUndercategoryFiberRestrict (sectionInTriangle α b) targetPoint
              (sliceVertexInTriangle g' b)) ≅
          CategoryTheory.Arrow.mk
            (terminalComparison (sectionInTriangle α b) (sliceVertexInTriangle g' b)) :=
        CategoryTheory.Arrow.isoMk (Iso.refl _) (pointFiberIso _ _) (Category.id_comp _).symm
      exact (trivialKanFibrations.arrow_mk_iso_iff he).2 htriv
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations htriv')
  have h3 : IsIso (toKanHomotopyCategory.map (sliceToTrianglePointMap α targetPoint g' b)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_sliceToTrianglePointMap α targetPoint g' b)
  have hComp : IsIso (toKanHomotopyCategory.map (sliceToTriangleCompositionMap α g' b) ≫
      toKanHomotopyCategory.map
        (simplicialUndercategoryFiberRestrict (sectionInTriangle α b) targetPoint
          (sliceVertexInTriangle g' b))) := by
    rw [← Functor.map_comp, hsq, Functor.map_comp]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map (sliceToTriangleCompositionMap α g' b))
      (toKanHomotopyCategory.map
        (simplicialUndercategoryFiberRestrict (sectionInTriangle α b) targetPoint
          (sliceVertexInTriangle g' b))))

/-- The pullback square edge in `Fun(Δ¹, C)` from `Ph'.functor g_slice` to `g_slice` associated
to a `SlicePullback Ph'` along `fiberTargetEdgeOfVertex b`. -/
@[expose] def cartesianSquareEdge
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    Edge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (Ph'.functor.app (op ⦋0⦌) g_slice))
      ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice) :=
  Edge.mk
    (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge g_slice ≫ Ph'.square))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge g_slice =
          SSet.yonedaEquiv.symm g_slice ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, SSet.ι₀, SSet.comp_const]
        · simp [IntervalCorrespondence.intervalEdge, SSet.ι₀, stdSimplex.δ_one_eq_const]
      rw [h0, Category.assoc, Ph'.square_zero, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge g_slice =
          SSet.yonedaEquiv.symm g_slice ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, SSet.ι₁, SSet.comp_const]
        · simp [IntervalCorrespondence.intervalEdge, SSet.ι₁, stdSimplex.δ_zero_eq_const]
      rw [h1, Category.assoc, Ph'.square_one, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

/-- Postcomposition in `h(Fun(Δ¹, C))` carrying a morphism `φ : f_slice ⟶ Ph'.functor g_slice` in
`h(C_{/S})` to a square `f_arr ⟶ g` in `h(Fun(Δ¹, C))`. -/
@[expose] def postcompCartSquare
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice)) :
    HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice) :=
  eqToHom (congrArg HomotopyCategory.mk (by
    rw [sectionArrow, ← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
    (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ ≫
    homMk (cartesianSquareEdge g_slice b Ph')

/-- Lift the Cartesian pullback square `IntervalCorrespondence.intervalEdge g_slice ≫ Ph'.square`
into `trianglePullback b` over the `1 → 2` edge of `ArrowShape ⋆ Δ[0]`. -/
private def cartesianEdgeInTriangle
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    (Δ[1] : SSet.{u}) ⟶ trianglePullback b :=
  pullback.lift
    (IntervalCorrespondence.intervalEdge g_slice ≫ Ph'.square)
    (arrowShapeIso.inv ≫ simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 (Δ[0] : SSet.{u})))
    (by
      rw [Category.assoc, Ph'.square_target, ← Category.assoc]
      have h1 : IntervalCorrespondence.intervalEdge g_slice ≫ snd _ (Δ[1] : SSet.{u}) = 𝟙 Δ[1] := by
        simp [IntervalCorrespondence.intervalEdge]
      rw [h1, Category.id_comp, yonedaEquiv_symm_fiberTargetEdgeOfVertex, Category.assoc])

private theorem cartesianEdgeInTriangle_base
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    cartesianEdgeInTriangle g_slice b Ph' ≫ pullback.snd _ _ ≫ arrowTriangleIso.hom =
      stdSimplex.δ (0 : Fin 3) := by
  rw [cartesianEdgeInTriangle, pullback.lift_snd_assoc]
  apply stdSimplex_hom_ext_on_vertices
  intro v
  have hv : v = stdSimplex.obj₀Equiv.symm 0 ∨ v = stdSimplex.obj₀Equiv.symm 1 := by
    generalize hj : stdSimplex.obj₀Equiv v = j
    fin_cases j
    · left; exact (stdSimplex.obj₀Equiv.symm_apply_apply v).symm.trans (congrArg _ hj)
    · right; exact (stdSimplex.obj₀Equiv.symm_apply_apply v).symm.trans (congrArg _ hj)
  rcases hv with rfl | rfl
  · have h0 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, h0, ← Category.assoc,
      ← Category.assoc]
    have hinv : stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.{u}.inv = sourcePoint := by
      rw [← sourcePoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hinv, Category.assoc]
    dsimp only [sourcePoint, arrowTriangleIso]
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
      simplicialJoinInl_naturality_assoc, simplicialJoinInl_naturality_assoc,
      ← Category.assoc targetPoint arrowShapeIso.hom, targetPoint_arrowShapeIso,
      simplicialJoinStdIso_inl]
    apply stdSimplex_hom_ext_on_vertices
    intro w
    obtain rfl : w = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    apply stdSimplex.ext; intro z; fin_cases z; rfl
  · have h1 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, h1, ← Category.assoc,
      ← Category.assoc]
    have hinv : stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.{u}.inv = targetPoint := by
      rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hinv, Category.assoc]
    dsimp only [targetPoint, arrowTriangleIso]
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
      simplicialJoinInr_naturality_assoc, Category.id_comp,
      simplicialJoinInr_naturality_assoc, Category.id_comp,
      simplicialJoinStdIso_inr]
    apply stdSimplex_hom_ext_on_vertices
    intro w
    obtain rfl : w = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    apply stdSimplex.ext; intro z; fin_cases z; rfl

private theorem δ_one_cartesianEdgeInTriangle
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    stdSimplex.δ (1 : Fin 2) ≫ cartesianEdgeInTriangle g_slice b Ph' =
      sliceVertexInTriangle (Ph'.functor.app (op ⦋0⦌) g_slice) b := by
  apply pullback.hom_ext
  · rw [Category.assoc, cartesianEdgeInTriangle, pullback.lift_fst, sliceVertexInTriangle,
      pullback.lift_fst]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge g_slice =
        SSet.yonedaEquiv.symm g_slice ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.ι₀, SSet.comp_const]
      · simp [IntervalCorrespondence.intervalEdge, SSet.ι₀, stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, h0, Category.assoc, Ph'.square_zero, ← Category.assoc,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.const_comp]
  · rw [Category.assoc, cartesianEdgeInTriangle, pullback.lift_snd, sliceVertexInTriangle,
      pullback.lift_snd, ← Category.assoc]
    have hinv : stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.{u}.inv = sourcePoint := by
      rw [← sourcePoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hinv, simplicialJoinInl_naturality]

private theorem δ_zero_cartesianEdgeInTriangle
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    stdSimplex.δ (0 : Fin 2) ≫ cartesianEdgeInTriangle g_slice b Ph' =
      targetInTriangle ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)
        (overcategoryArrow_app_arrowEndpoint_one Y g_slice) b := by
  apply pullback.hom_ext
  · rw [Category.assoc, cartesianEdgeInTriangle, pullback.lift_fst, targetInTriangle,
      pullback.lift_fst]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge g_slice =
        SSet.yonedaEquiv.symm g_slice ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.ι₁, SSet.comp_const]
      · simp [IntervalCorrespondence.intervalEdge, SSet.ι₁, stdSimplex.δ_zero_eq_const]
    rw [← Category.assoc, h1, Category.assoc, Ph'.square_one, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp]
  · rw [Category.assoc, cartesianEdgeInTriangle, pullback.lift_snd, targetInTriangle,
      pullback.lift_snd, ← Category.assoc]
    have hinv : stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.{u}.inv = targetPoint := by
      rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hinv, simplicialJoinInr_naturality, Category.id_comp]

private theorem isCartesianEdge_cartesianEdgeInTriangle [C.Quasicategory]
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    IsCartesianEdge (pullback.snd (arrowEndpoint C 1) (baseTriangleOfVertex b) ≫
      arrowTriangleIso.hom) (cartesianEdgeInTriangle g_slice b Ph') := by
  have h1 : IsCartesianEdge (pullback.snd (arrowEndpoint C 1) (baseTriangleOfVertex b))
      (cartesianEdgeInTriangle g_slice b Ph') :=
    isCartesianEdge_of_isPullback
      (IsPullback.of_hasPullback (arrowEndpoint C 1) (baseTriangleOfVertex b))
      (cartesianEdgeInTriangle g_slice b Ph')
      (by
        rw [cartesianEdgeInTriangle, pullback.lift_fst]
        exact Ph'.isCartesianEdge_square g_slice)
  exact isCartesianEdge_comp _ arrowTriangleIso.hom _ h1 (isCartesianEdge_of_isIso _ _)

/-- Helper: strict pullback of `pullback.snd (simplicialUndercategoryProjection p) e` along a vertex
`v : Δ[0] ⟶ Δ[1]` identifies with `simplicialUndercategoryFiber p (v ≫ e)`. -/
private def pullbackUndercategoryEdgeIso {K M : SSet.{u}} (p : K ⟶ M)
    (e : (Δ[1] : SSet.{u}) ⟶ M) (v : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    pullback (pullback.snd (simplicialUndercategoryProjection p) e) v ≅
      simplicialUndercategoryFiber p (v ≫ e) :=
  ((IsPullback.of_hasPullback (pullback.snd (simplicialUndercategoryProjection p) e) v).paste_horiz
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection p) e)).isoPullback

private theorem pullbackUndercategoryEdgeIso_hom_fst {K M : SSet.{u}} (p : K ⟶ M)
    (e : (Δ[1] : SSet.{u}) ⟶ M) (v : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    (pullbackUndercategoryEdgeIso p e v).hom ≫
        pullback.fst (simplicialUndercategoryProjection p) (v ≫ e) =
      pullback.fst _ _ ≫ pullback.fst _ _ :=
  IsPullback.isoPullback_hom_fst _

/-- Helper: strict pullback of a component summand `componentSubcomplex P ⊆ E` along any map
`v : Δ[0] ⟶ B` over a projection `π : E ⟶ B` is isomorphic to the component summand of
`pullback π v` pulled back along `pullback.fst π v`. -/
private def pullbackComponentSummandIso {E B : SSet.{u}} (π : E ⟶ B)
    (P : π₀ E → Prop) (v : (Δ[0] : SSet.{u}) ⟶ B) :
    pullback ((componentSubcomplex P).ι ≫ π) v ≅
      (componentSubcomplex (fun c ↦ P (mapπ₀ (pullback.fst π v) c)) : SSet.{u}) :=
  let k := pullback.fst π v
  have hTop := (LeanFormalizations.Quasicategories.isPullback_componentSubcomplexMap k
    (fun c ↦ P (mapπ₀ k c)) P (fun _ ↦ Iff.rfl)).flip
  have hBot := IsPullback.of_hasPullback π v
  (hTop.paste_vert hBot).isoPullback.symm

private theorem pullbackComponentSummandIso_hom_ι_fst {E B : SSet.{u}} (π : E ⟶ B)
    (P : π₀ E → Prop) (v : (Δ[0] : SSet.{u}) ⟶ B) :
    (pullbackComponentSummandIso π P v).hom ≫
      (componentSubcomplex (fun c ↦ P (mapπ₀ (pullback.fst π v) c))).ι ≫ pullback.fst π v =
    pullback.fst ((componentSubcomplex P).ι ≫ π) v ≫ (componentSubcomplex P).ι := by
  let k := pullback.fst π v
  have hTop := (LeanFormalizations.Quasicategories.isPullback_componentSubcomplexMap k
    (fun c ↦ P (mapπ₀ k c)) P (fun _ ↦ Iff.rfl)).flip
  have hBot := IsPullback.of_hasPullback π v
  calc (pullbackComponentSummandIso π P v).hom ≫
        (componentSubcomplex (fun c ↦ P (mapπ₀ k c))).ι ≫ k
      = (hTop.paste_vert hBot).isoPullback.inv ≫
          (LeanFormalizations.Quasicategories.componentSubcomplexMap k
            (fun c ↦ P (mapπ₀ k c)) P (fun _ h ↦ h) ≫ (componentSubcomplex P).ι) :=
        congrArg ((hTop.paste_vert hBot).isoPullback.inv ≫ ·)
          (LeanFormalizations.Quasicategories.componentSubcomplexMap_ι k _ P _).symm
    _ = ((hTop.paste_vert hBot).isoPullback.inv ≫
          LeanFormalizations.Quasicategories.componentSubcomplexMap k
            (fun c ↦ P (mapπ₀ k c)) P (fun _ h ↦ h)) ≫ (componentSubcomplex P).ι :=
        (Category.assoc _ _ _).symm
    _ = pullback.fst ((componentSubcomplex P).ι ≫ π) v ≫ (componentSubcomplex P).ι :=
        congrArg (· ≫ (componentSubcomplex P).ι) (hTop.paste_vert hBot).isoPullback_inv_fst

/-- Extract the underlying edge `x ⟶ y` of a vertex of `simplicialUndercategory (SSet.const x)`. -/
private def edgeOfUndercategoryVertex {M : SSet.{u}} {x : M _⦋0⦌}
    (u : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌) :
    Edge x ((simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌) u) :=
  Edge.mk
    (SSet.yonedaEquiv (arrowShapeIso.inv ≫
      (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) u).val))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.{u}.inv = sourcePoint := by
        rw [← sourcePoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h0, (simplicialUndercategoryVertexEquiv _ u).property, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.{u}.inv = targetPoint := by
        rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h1]
      have hproj : SSet.const ((simplicialUndercategoryProjection
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)).app (op ⦋0⦌) u) =
          targetPoint ≫ (simplicialUndercategoryVertexEquiv
            (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) u).val := by
        rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp,
          simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
      rw [← hproj, SSet.yonedaEquiv_const])

/-- For any `1`-simplex `σ` in `simplicialUndercategory (SSet.const x)`, the target edge of `σ`
is homotopically the composition of the source edge of `σ` with the projected edge in `M`. -/
private theorem homMk_edgeOfUndercategoryVertex_comp {M : SSet.{u}} [M.Quasicategory] {x : M _⦋0⦌}
    {u v : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)) _⦋0⦌}
    (σ : Edge u v) :
    homMk (edgeOfUndercategoryVertex u) ≫
      homMk (σ.map (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M))) =
      homMk (edgeOfUndercategoryVertex v) := by
  let ψ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ M :=
    (simplicialUndercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) Δ[1]
      (SSet.yonedaEquiv.symm σ.edge)).val
  let τ : (Δ[2] : SSet.{u}) ⟶ M := (prefixPointJoinStdIso 1).inv ≫ ψ
  have hcomp : Edge.CompStruct (edgeOfUndercategoryVertex u)
      (σ.map (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)))
      (edgeOfUndercategoryVertex v) := by
    refine Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hδ2 : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
            (prefixPointJoinStdIso 1).inv =
          arrowShapeIso.inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
        apply (cancel_mono (prefixPointJoinStdIso 1).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply stdSimplex_hom_ext_on_vertices
        intro w
        have hw : w = stdSimplex.obj₀Equiv.symm 0 ∨ w = stdSimplex.obj₀Equiv.symm 1 := by
          generalize hj : stdSimplex.obj₀Equiv w = j
          fin_cases j
          · left; exact (stdSimplex.obj₀Equiv.symm_apply_apply w).symm.trans (congrArg _ hj)
          · right; exact (stdSimplex.obj₀Equiv.symm_apply_apply w).symm.trans (congrArg _ hj)
        rcases hw with rfl | rfl
        · apply SSet.yonedaEquiv.symm.injective
          have h0 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
              stdSimplex.δ (1 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
          rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, h0]
          have hinv : stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.{u}.inv = sourcePoint := by
            rw [← sourcePoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          have hr : stdSimplex.δ (1 : Fin 2) ≫
              ((arrowShapeIso.inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫
                (prefixPointJoinStdIso 1).hom) =
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) :=
            calc _ = ((stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.inv) ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫
                    (prefixPointJoinStdIso 1).hom := by
                  exact (Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (prefixPointJoinStdIso 1).hom) (Category.assoc _ _ _).symm)
              _ = (sourcePoint ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫
                    (prefixPointJoinStdIso 1).hom := by rw [hinv]
              _ = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (prefixPointJoinStdIso 1).hom := by
                  congr 1; dsimp only [sourcePoint]; rw [simplicialJoinInl_naturality, Category.id_comp]
              _ = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) :=
                  LeanFormalizations.Quasicategories.prefixPointJoinStdIso_point 1
          refine Eq.trans ?_ hr.symm
          apply stdSimplex_hom_ext_on_vertices
          intro z
          obtain rfl : z = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
          apply stdSimplex.ext; intro k; fin_cases k; rfl
        · apply SSet.yonedaEquiv.symm.injective
          have h1 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
              stdSimplex.δ (0 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
          rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, h1]
          have hinv : stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.{u}.inv = targetPoint := by
            rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          have hr : stdSimplex.δ (0 : Fin 2) ≫
              ((arrowShapeIso.inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫
                (prefixPointJoinStdIso 1).hom) =
              stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
            calc _ = ((stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.inv) ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫
                    (prefixPointJoinStdIso 1).hom := by
                  exact (Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (prefixPointJoinStdIso 1).hom) (Category.assoc _ _ _).symm)
              _ = (targetPoint ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫
                    (prefixPointJoinStdIso 1).hom := by rw [hinv]
              _ = (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1]) ≫
                    (prefixPointJoinStdIso 1).hom := by
                  congr 1; dsimp only [targetPoint]; exact simplicialJoinInr_naturality _ _
              _ = stdSimplex.δ (1 : Fin 2) ≫
                    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (prefixPointJoinStdIso 1).hom) :=
                  Category.assoc _ _ _
              _ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
                  congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) (prefixPointJoinStdIso_base 1)
          refine Eq.trans ?_ hr.symm
          apply stdSimplex_hom_ext_on_vertices
          intro z
          obtain rfl : z = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
          apply stdSimplex.ext; intro k; fin_cases k; rfl
      have hface : stdSimplex.δ (2 : Fin 3) ≫ τ =
          arrowShapeIso.inv ≫
            (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) u).val :=
        calc stdSimplex.δ (2 : Fin 3) ≫ τ
            = (stdSimplex.δ (2 : Fin 3) ≫ (prefixPointJoinStdIso 1).inv) ≫ ψ :=
              (Category.assoc _ _ _).symm
          _ = (arrowShapeIso.inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫ ψ :=
              congrArg (· ≫ ψ) hδ2
          _ = arrowShapeIso.inv ≫
                (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ ψ) :=
              Category.assoc _ _ _
          _ = arrowShapeIso.inv ≫
                (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) u).val := by
              congr 1
              dsimp only [ψ]
              have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm σ.edge =
                  SSet.yonedaEquiv.symm u := SSet.yonedaEquiv.injective (by
                rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact σ.src_eq)
              rw [← simplicialUndercategoryHomEquiv_naturality, hδ1,
                ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg SSet.yonedaEquiv hface
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hδ0 : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
            (prefixPointJoinStdIso 1).inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
        apply (cancel_mono (prefixPointJoinStdIso 1).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (prefixPointJoinStdIso_base 1).symm
      have hface : stdSimplex.δ (0 : Fin 3) ≫ τ =
          SSet.yonedaEquiv.symm σ.edge ≫
            simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) :=
        calc stdSimplex.δ (0 : Fin 3) ≫ τ
            = (stdSimplex.δ (0 : Fin 3) ≫ (prefixPointJoinStdIso 1).inv) ≫ ψ :=
              (Category.assoc _ _ _).symm
          _ = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ ψ := congrArg (· ≫ ψ) hδ0
          _ = SSet.yonedaEquiv.symm σ.edge ≫
                simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) :=
              (simplicialUndercategoryProjection_homEquiv _ _).symm
      rw [hface, Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hδ1 : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
            (prefixPointJoinStdIso 1).inv =
          arrowShapeIso.inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
        apply (cancel_mono (prefixPointJoinStdIso 1).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply stdSimplex_hom_ext_on_vertices
        intro w
        have hw : w = stdSimplex.obj₀Equiv.symm 0 ∨ w = stdSimplex.obj₀Equiv.symm 1 := by
          generalize hj : stdSimplex.obj₀Equiv w = j
          fin_cases j
          · left; exact (stdSimplex.obj₀Equiv.symm_apply_apply w).symm.trans (congrArg _ hj)
          · right; exact (stdSimplex.obj₀Equiv.symm_apply_apply w).symm.trans (congrArg _ hj)
        rcases hw with rfl | rfl
        · apply SSet.yonedaEquiv.symm.injective
          have h0 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
              stdSimplex.δ (1 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
          rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, h0]
          have hinv : stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.{u}.inv = sourcePoint := by
            rw [← sourcePoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          have hr : stdSimplex.δ (1 : Fin 2) ≫
              ((arrowShapeIso.inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫
                (prefixPointJoinStdIso 1).hom) =
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) :=
            calc _ = ((stdSimplex.δ (1 : Fin 2) ≫ arrowShapeIso.inv) ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫
                    (prefixPointJoinStdIso 1).hom := by
                  exact (Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (prefixPointJoinStdIso 1).hom) (Category.assoc _ _ _).symm)
              _ = (sourcePoint ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫
                    (prefixPointJoinStdIso 1).hom := by rw [hinv]
              _ = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (prefixPointJoinStdIso 1).hom := by
                  congr 1; dsimp only [sourcePoint]; rw [simplicialJoinInl_naturality, Category.id_comp]
              _ = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) :=
                  LeanFormalizations.Quasicategories.prefixPointJoinStdIso_point 1
          refine Eq.trans ?_ hr.symm
          apply stdSimplex_hom_ext_on_vertices
          intro z
          obtain rfl : z = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
          apply stdSimplex.ext; intro k; fin_cases k; rfl
        · apply SSet.yonedaEquiv.symm.injective
          have h1 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
              stdSimplex.δ (0 : Fin 2) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
          rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, h1]
          have hinv : stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.{u}.inv = targetPoint := by
            rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          have hr : stdSimplex.δ (0 : Fin 2) ≫
              ((arrowShapeIso.inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫
                (prefixPointJoinStdIso 1).hom) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
            calc _ = ((stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.inv) ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫
                    (prefixPointJoinStdIso 1).hom := by
                  exact (Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ (prefixPointJoinStdIso 1).hom) (Category.assoc _ _ _).symm)
              _ = (targetPoint ≫
                    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫
                    (prefixPointJoinStdIso 1).hom := by rw [hinv]
              _ = (stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1]) ≫
                    (prefixPointJoinStdIso 1).hom := by
                  congr 1; dsimp only [targetPoint]; exact simplicialJoinInr_naturality _ _
              _ = stdSimplex.δ (0 : Fin 2) ≫
                    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (prefixPointJoinStdIso 1).hom) :=
                  Category.assoc _ _ _
              _ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
                  congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) (prefixPointJoinStdIso_base 1)
          refine Eq.trans ?_ hr.symm
          apply stdSimplex_hom_ext_on_vertices
          intro z
          obtain rfl : z = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
          apply stdSimplex.ext; intro k; fin_cases k; rfl
      have hface : stdSimplex.δ (1 : Fin 3) ≫ τ =
          arrowShapeIso.inv ≫
            (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) v).val :=
        calc stdSimplex.δ (1 : Fin 3) ≫ τ
            = (stdSimplex.δ (1 : Fin 3) ≫ (prefixPointJoinStdIso 1).inv) ≫ ψ :=
              (Category.assoc _ _ _).symm
          _ = (arrowShapeIso.inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫ ψ :=
              congrArg (· ≫ ψ) hδ1
          _ = arrowShapeIso.inv ≫
                (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ ψ) :=
              Category.assoc _ _ _
          _ = arrowShapeIso.inv ≫
                (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) v).val := by
              congr 1
              dsimp only [ψ]
              have hδ0' : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm σ.edge =
                  SSet.yonedaEquiv.symm v := SSet.yonedaEquiv.injective (by
                rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact σ.tgt_eq)
              rw [← simplicialUndercategoryHomEquiv_naturality, hδ0',
                ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg SSet.yonedaEquiv hface
  exact SSet.HomotopyCategory.homMk_comp_homMk hcomp

/-- For any vertex `v` of `simplicialUndercategoryFiber (SSet.const x) (SSet.const y)`,
`leftMappingSpaceComponentsEquiv x y` evaluates on `v` to `homMk` of `edgeOfUndercategoryVertex`. -/
private theorem leftMappingSpaceComponentsEquiv_mk_eq_homMk {M : SSet.{u}} [M.Quasicategory]
    (x y : M _⦋0⦌)
    (v : (simplicialUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) (SSet.const y)) _⦋0⦌) :
    leftMappingSpaceComponentsEquiv x y
      (π₀.mk ((simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).hom.app (op ⦋0⦌) v)) =
      homMk ((edgeOfUndercategoryVertex
        ((pullback.fst (simplicialUndercategoryProjection (SSet.const x)) (SSet.const y)).app
          (op ⦋0⦌) v)).ofEq rfl (by
            have h := ConcreteCategory.congr_hom
              (congr_app (pullback.condition
                (f := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M))
                (g := SSet.const y)) (op ⦋0⦌)) v
            rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
              ConcreteCategory.comp_apply] at h
            exact h.trans (const_app_zero y _))) := by
  let v' := (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).hom.app (op ⦋0⦌) v
  let e : Edge x y := (edgeOfUndercategoryVertex
    ((pullback.fst (simplicialUndercategoryProjection (SSet.const x)) (SSet.const y)).app
      (op ⦋0⦌) v)).ofEq rfl (by
        have h := ConcreteCategory.congr_hom
          (congr_app (pullback.condition
            (f := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M))
            (g := SSet.const y)) (op ⦋0⦌)) v
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
          ConcreteCategory.comp_apply] at h
        exact h.trans (const_app_zero y _))
  have hL : (LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y
      (SSet.yonedaEquiv.symm v')).val =
      (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)
        ((pullback.fst (simplicialUndercategoryProjection (SSet.const x)) (SSet.const y)).app
          (op ⦋0⦌) v)).val := by
    rw [LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_standard_val]
    have h1 : SSet.yonedaEquiv.symm v' ≫
          pullback.fst (LeanFormalizations.Quasicategories.joinExtensionsProjection
            (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)) (SSet.const y) =
        SSet.yonedaEquiv.symm v ≫
          pullback.fst (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M))
            (SSet.const y) ≫ (simplicialUndercategoryIsoShared (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)).hom :=
      calc SSet.yonedaEquiv.symm v' ≫ _
          = (SSet.yonedaEquiv.symm v ≫
              (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).hom) ≫ _ :=
            congrArg (· ≫ _) (SSet.yonedaEquiv_symm_comp _ _).symm
        _ = SSet.yonedaEquiv.symm v ≫
              ((simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).hom ≫ _) :=
            Category.assoc _ _ _
        _ = _ := congrArg (SSet.yonedaEquiv.symm v ≫ ·)
            (simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst x y)
    rw [h1, ← Category.assoc, SSet.yonedaEquiv_comp, simplicialUndercategoryIsoShared_hom_app_right,
      ← simplicialUndercategoryHomEquiv_stdSimplex_right (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) ⦋0⦌]
    refine Eq.trans ?_ (simplicialUndercategoryVertexEquiv_apply_val _ _).symm
    exact congrArg (fun k ↦ (simplicialUndercategoryHomEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) Δ[0] k).val)
      (SSet.yonedaEquiv_symm_comp _ _)
  have hCyl : (LeanFormalizations.Quasicategories.cylinderMappingFiberVertexEquiv x y
      ((LeanFormalizations.Quasicategories.leftMappingSpaceToCylinderFiber x y).app (op ⦋0⦌) v')) = e := by
    let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
    let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
    let e_id : (Δ[1] : SSet.{u}).Edge v₀ v₁ :=
      Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
          apply stdSimplex.obj₀Equiv.injective; rfl)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
          apply stdSimplex.obj₀Equiv.injective; rfl)
    let u_id : (LeanFormalizations.Quasicategories.cylinderMappingFiber v₀ v₁) _⦋0⦌ :=
      (LeanFormalizations.Quasicategories.cylinderMappingFiberVertexEquiv v₀ v₁).symm e_id
    have huid : (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv v₀ v₁
        (SSet.yonedaEquiv.symm u_id)).val = fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      apply stdSimplex_hom_ext_on_vertices
      intro w
      have h0 := (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv v₀ v₁
        (SSet.yonedaEquiv.symm u_id)).property.1
      have h1 := (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv v₀ v₁
        (SSet.yonedaEquiv.symm u_id)).property.2
      have hw : w.1 = v₀ ∨ w.1 = v₁ := by
        generalize hj : stdSimplex.obj₀Equiv w.1 = j
        fin_cases j
        · left; exact (stdSimplex.obj₀Equiv.symm_apply_apply w.1).symm.trans (congrArg _ hj)
        · right; exact (stdSimplex.obj₀Equiv.symm_apply_apply w.1).symm.trans (congrArg _ hj)
      rcases hw with hw0 | hw1
      · have hpt : w = (LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[0] : SSet.{u})).app
            (op ⦋0⦌) w.2 := by
          apply Prod.ext
          · exact hw0
          · apply stdSimplex.obj₀Equiv.injective; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [hpt]
        have := ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) w.2
        exact this.trans rfl
      · have hpt : w = (LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[0] : SSet.{u})).app
            (op ⦋0⦌) w.2 := by
          apply Prod.ext
          · exact hw1
          · apply stdSimplex.obj₀Equiv.injective; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [hpt]
        have := ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) w.2
        exact this.trans rfl
    let m : (Δ[1] : SSet.{u}) ⟶ M := SSet.yonedaEquiv.symm e.edge
    have hm₀ : m.app (op ⦋0⦌) v₀ = x := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.yonedaEquiv.symm x := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact e.src_eq
      have hv0 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) = v₀ := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hv0] using
        congrArg SSet.yonedaEquiv h0
    have hm₁ : m.app (op ⦋0⦌) v₁ = y := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.yonedaEquiv.symm y := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact e.tgt_eq
      have hv1 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) = v₁ := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hv1] using
        congrArg SSet.yonedaEquiv h1
    have hcomp := LeanFormalizations.Quasicategories.leftMappingSpaceToCylinderFiber_computation x y
      (SSet.yonedaEquiv.symm v')
    rw [SSet.yonedaEquiv_symm_comp] at hcomp
    have har : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom =
        arrowShapeIso.{u}.hom := by
      apply hom_eq_of_inl_inr_stdSimplex
      · refine (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans ?_
        rw [sourcePoint_arrowShapeIso]
        exact congrArg stdSimplex.map (by decide)
      · refine (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans ?_
        rw [targetPoint_arrowShapeIso]
        exact congrArg stdSimplex.map (by decide)
    have hfst : LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin.{u} 0 =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫ arrowShapeIso.{u}.inv := by
      apply (cancel_mono arrowShapeIso.{u}.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← har]
      exact LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin_zero_comp_std
    have hval : (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv x y
        (SSet.yonedaEquiv.symm
          ((LeanFormalizations.Quasicategories.leftMappingSpaceToCylinderFiber x y).app (op ⦋0⦌) v'))).val =
        fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ m :=
      calc _ = LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin.{u} 0 ≫
              (LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y
                (SSet.yonedaEquiv.symm v')).val := hcomp
        _ = (fst (Δ[1] : SSet.{u}) Δ[0] ≫ arrowShapeIso.{u}.inv) ≫
              (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)
                ((pullback.fst (simplicialUndercategoryProjection (SSet.const x)) (SSet.const y)).app
                  (op ⦋0⦌) v)).val := by rw [hfst, hL]; rfl
        _ = fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
              (arrowShapeIso.{u}.inv ≫
                (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M)
                  ((pullback.fst (simplicialUndercategoryProjection (SSet.const x)) (SSet.const y)).app
                    (op ⦋0⦌) v)).val) := Category.assoc _ _ _
        _ = fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ m :=
            congrArg (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ ·) (Equiv.symm_apply_apply _ _).symm
    have key : ∀ (x' y' : M _⦋0⦌) (hx' : m.app (op ⦋0⦌) v₀ = x') (hy' : m.app (op ⦋0⦌) v₁ = y')
        (u : (LeanFormalizations.Quasicategories.cylinderMappingFiber x' y') _⦋0⦌),
        (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv x' y' (SSet.yonedaEquiv.symm u)).val =
          fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ m →
        (LeanFormalizations.Quasicategories.cylinderMappingFiberVertexEquiv x' y' u).edge =
          SSet.yonedaEquiv m := by
      rintro _ _ rfl rfl u hu
      have hu_eq : u = (LeanFormalizations.Quasicategories.cylinderMappingFiberMap m v₀ v₁).app (op ⦋0⦌) u_id := by
        apply SSet.yonedaEquiv.symm.injective
        apply (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _).injective
        apply Subtype.ext
        rw [hu, ← SSet.yonedaEquiv_symm_comp,
          LeanFormalizations.Quasicategories.cylinderMappingFiberMap_homEquiv, huid]
      rw [hu_eq, LeanFormalizations.Quasicategories.cylinderMappingFiberVertexEquiv_naturality,
        Equiv.apply_symm_apply, Edge.map_edge]
      change m.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = SSet.yonedaEquiv m
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    apply Edge.ext
    rw [key x y hm₀ hm₁ _ hval, Equiv.apply_symm_apply]
  dsimp only [leftMappingSpaceComponentsEquiv, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [mapπ₀_mk, LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv_mk, hCyl]

/-- Evaluating `leftMappingSpaceComponentsEquiv` on `terminalComparison f (SSet.const y)` at a
vertex `x` gives `homMk` of the edge extracted from the restricted vertex. -/
private theorem leftMappingSpaceComponentsEquiv_terminalComparison_mk {M : SSet.{u}}
    [M.Quasicategory] (f : ArrowShape.{u} ⟶ M) (y : M _⦋0⦌)
    (x : (CompositionSpace f (SSet.const y)) _⦋0⦌) :
    let xTgt := (simplicialUndercategoryFiberRestrict f targetPoint (SSet.const y)).app (op ⦋0⦌) x
    let ha : SSet.const (SSet.yonedaEquiv (targetPoint ≫ f)) = targetPoint ≫ f := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    let xCast := (eqToIso (congrArg (fun p ↦ simplicialUndercategoryFiber p (SSet.const y))
      ha.symm)).hom.app (op ⦋0⦌) xTgt
    leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv (targetPoint ≫ f))
      (SSet.yonedaEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ M))
      (mapπ₀ (terminalComparison f (SSet.const y)) (π₀.mk x)) ≫
      eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const y)) =
    homMk ((edgeOfUndercategoryVertex
      ((pullback.fst (simplicialUndercategoryProjection
        (SSet.const (SSet.yonedaEquiv (targetPoint ≫ f)))) (SSet.const y)).app (op ⦋0⦌)
        xCast)).ofEq rfl (by
          have h := ConcreteCategory.congr_hom
            (congr_app (pullback.condition
              (f := simplicialUndercategoryProjection
                (SSet.const (SSet.yonedaEquiv (targetPoint ≫ f))))
              (g := SSet.const y)) (op ⦋0⦌)) xCast
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
            ConcreteCategory.comp_apply] at h
          exact h.trans (const_app_zero y _))) := by
  intro xTgt ha xCast
  have key : ∀ (x0 y0 : M _⦋0⦌) (a y' : (Δ[0] : SSet.{u}) ⟶ M)
      (hx0 : SSet.yonedaEquiv a = x0) (hy0 : SSet.yonedaEquiv y' = y0)
      (z : (simplicialUndercategoryFiber a y') _⦋0⦌),
      leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv a) (SSet.yonedaEquiv y')
        (mapπ₀ (pointFiberIso a y').hom (π₀.mk z)) ≫
        eqToHom (congrArg HomotopyCategory.mk hy0) =
      eqToHom (congrArg HomotopyCategory.mk hx0) ≫
      leftMappingSpaceComponentsEquiv x0 y0
        (π₀.mk ((simplicialUndercategoryPointFiberIsoLeftMappingSpace x0 y0).hom.app
          (op ⦋0⦌) ((eqToIso (congrArg₂ simplicialUndercategoryFiber
            (show a = SSet.const x0 by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const, hx0])
            (show y' = SSet.const y0 by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const, hy0]))).hom.app
            (op ⦋0⦌) z))) := by
    rintro _ _ a y' rfl rfl z
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, mapπ₀_mk]
    dsimp only [pointFiberIso, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
    rfl
  have hstep : mapπ₀ (UndercategoryMappingFiber.terminalComparison f (SSet.const y)) (π₀.mk x) =
      mapπ₀ (pointFiberIso (targetPoint ≫ f) (SSet.const y)).hom (π₀.mk xTgt) := by
    dsimp only [UndercategoryMappingFiber.terminalComparison, xTgt]
    rw [mapπ₀_comp_apply, mapπ₀_mk]
  rw [hstep, key (SSet.yonedaEquiv (targetPoint ≫ f)) y (targetPoint ≫ f) (SSet.const y)
    rfl (SSet.yonedaEquiv_const y) xTgt, eqToHom_refl, Category.id_comp]
  exact leftMappingSpaceComponentsEquiv_mk_eq_homMk (SSet.yonedaEquiv (targetPoint ≫ f)) y xCast

/-- Vertex-level homotopy-class classifier on `U = pullback (simplicialUndercategoryProjection (targetPoint ≫ αβ)) eCart`
used in `hasSimplicialHomotopyInverse_fiberSummand_of_sliceSummand`. -/
private def fiberTransportEvalU0 [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (u : (pullback (simplicialUndercategoryProjection (targetPoint ≫ sectionInTriangle α b))
      (cartesianEdgeInTriangle g_slice b Ph')) _⦋0⦌) :
    HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice) :=
  let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
  let hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y :=
    overcategoryArrow_app_arrowEndpoint_one Y g_slice
  let g' := Ph'.functor.app (op ⦋0⦌) g_slice
  let M := trianglePullback b
  let : (ihom (Δ[1] : SSet.{u}) |>.obj C).Quasicategory := functorSimplicialSet_quasicategory Δ[1] C
  let αβ := sectionInTriangle α b
  let gβ := targetInTriangle g hg₁ b
  let g'₁ := sliceVertexInTriangle g' b
  let eCart := cartesianEdgeInTriangle g_slice b Ph'
  let πU := pullback.snd (simplicialUndercategoryProjection (targetPoint ≫ αβ)) eCart
  let fArr : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ := SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)
  let toArr : M ⟶ (ihom (Δ[1] : SSet.{u})).obj C := pullback.fst (arrowEndpoint C 1) (baseTriangleOfVertex b)
  let fβ : M _⦋0⦌ := SSet.yonedaEquiv (targetPoint ≫ αβ)
  have hfβ_toArr : toArr.app (op ⦋0⦌) fβ = fArr := by
    dsimp only [fβ, fArr, toArr, αβ, sectionInTriangle]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
  have hfβ_eq : SSet.const fβ = targetPoint ≫ αβ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  let eU_cast : simplicialUndercategory (targetPoint ≫ αβ) ≅ simplicialUndercategory (SSet.const fβ) :=
    eqToIso (congrArg simplicialUndercategory hfβ_eq.symm)
  have hproj_cast : eU_cast.hom ≫ simplicialUndercategoryProjection (SSet.const fβ) =
      simplicialUndercategoryProjection (targetPoint ≫ αβ) := by
    have key : ∀ (p : (Δ[0] : SSet.{u}) ⟶ M) (hp : SSet.const fβ = p),
        (eqToIso (congrArg simplicialUndercategory hp.symm)).hom ≫
          simplicialUndercategoryProjection (SSet.const fβ) =
          simplicialUndercategoryProjection p := by
      rintro _ rfl; exact Category.id_comp _
    exact key _ hfβ_eq
  have hsqEdge_val : (toArr.app (op ⦋0⦌) (SSet.yonedaEquiv g'₁)) =
      (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g' := by
    dsimp only [g'₁, toArr, sliceVertexInTriangle]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hgβ_toArr : toArr.app (op ⦋0⦌) (SSet.yonedaEquiv gβ) = g := by
    dsimp only [gβ, toArr, targetInTriangle]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  let u₀ := eU_cast.hom.app (op ⦋0⦌) ((pullback.fst _ eCart).app (op ⦋0⦌) u)
  let eu : Edge fArr (toArr.app (op ⦋0⦌)
      ((simplicialUndercategoryProjection (SSet.const fβ)).app (op ⦋0⦌) u₀)) :=
    ((edgeOfUndercategoryVertex u₀).map toArr).ofEq hfβ_toArr rfl
  have hbase_eq : (simplicialUndercategoryProjection (SSet.const fβ)).app (op ⦋0⦌) u₀ =
      eCart.app (op ⦋0⦌) (πU.app (op ⦋0⦌) u) := by
    have h1 := ConcreteCategory.congr_hom (congr_app hproj_cast (op ⦋0⦌))
      ((pullback.fst _ eCart).app (op ⦋0⦌) u)
    have h2 := ConcreteCategory.congr_hom (congr_app
      (pullback.condition (f := simplicialUndercategoryProjection (targetPoint ≫ αβ)) (g := eCart))
      (op ⦋0⦌)) u
    exact h1.trans h2
  if h0 : stdSimplex.obj₀Equiv (πU.app (op ⦋0⦌) u) = 0 then
    have hv0 : πU.app (op ⦋0⦌) u = stdSimplex.obj₀Equiv.symm 0 := by
      rw [← h0, Equiv.symm_apply_apply]
    have htgt0 : toArr.app (op ⦋0⦌) ((simplicialUndercategoryProjection (SSet.const fβ)).app (op ⦋0⦌) u₀) =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g' := by
      rw [hbase_eq, hv0]
      have hδ1 : stdSimplex.obj₀Equiv.symm (0 : Fin 2) = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [hδ1, ← SSet.yonedaEquiv_comp, δ_one_cartesianEdgeInTriangle, hsqEdge_val]
    homMk (eu.ofEq rfl htgt0) ≫ homMk (cartesianSquareEdge g_slice b Ph')
  else
    have hv1 : πU.app (op ⦋0⦌) u = stdSimplex.obj₀Equiv.symm 1 := by
      have h1 : stdSimplex.obj₀Equiv (πU.app (op ⦋0⦌) u) = 1 := by
        generalize hk : stdSimplex.obj₀Equiv (πU.app (op ⦋0⦌) u) = k at h0 ⊢
        fin_cases k
        · exact absurd rfl h0
        · rfl
      rw [← h1, Equiv.symm_apply_apply]
    have htgt1 : toArr.app (op ⦋0⦌) ((simplicialUndercategoryProjection (SSet.const fβ)).app (op ⦋0⦌) u₀) = g := by
      rw [hbase_eq, hv1]
      have hδ0 : stdSimplex.obj₀Equiv.symm (1 : Fin 2) = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [hδ0, ← SSet.yonedaEquiv_comp, δ_zero_cartesianEdgeInTriangle, hgβ_toArr]
    homMk (eu.ofEq rfl htgt1)

/-- `fiberTransportEvalU0` is constant on `1`-simplices of `U`, hence descends to `π₀ U`. -/
private theorem fiberTransportEvalU0_edge [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    {u v : (pullback (simplicialUndercategoryProjection (targetPoint ≫ sectionInTriangle α b))
      (cartesianEdgeInTriangle g_slice b Ph')) _⦋0⦌}
    (σ : Edge u v) :
    fiberTransportEvalU0 α g_slice b Ph' u = fiberTransportEvalU0 α g_slice b Ph' v := by
  let M := trianglePullback b
  let : M.Quasicategory := quasicategory_trianglePullback b
  let : (ihom (Δ[1] : SSet.{u}) |>.obj C).Quasicategory := functorSimplicialSet_quasicategory Δ[1] C
  let αβ := sectionInTriangle α b
  let eCart := cartesianEdgeInTriangle g_slice b Ph'
  let πU := pullback.snd (simplicialUndercategoryProjection (targetPoint ≫ αβ)) eCart
  let toArr : M ⟶ (ihom (Δ[1] : SSet.{u})).obj C := pullback.fst (arrowEndpoint C 1) (baseTriangleOfVertex b)
  let fβ : M _⦋0⦌ := SSet.yonedaEquiv (targetPoint ≫ αβ)
  have hfβ_eq : SSet.const fβ = targetPoint ≫ αβ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  let eU_cast : simplicialUndercategory (targetPoint ≫ αβ) ≅ simplicialUndercategory (SSet.const fβ) :=
    eqToIso (congrArg simplicialUndercategory hfβ_eq.symm)
  have hproj_cast : eU_cast.hom ≫ simplicialUndercategoryProjection (SSet.const fβ) =
      simplicialUndercategoryProjection (targetPoint ≫ αβ) := by
    have key : ∀ (p : (Δ[0] : SSet.{u}) ⟶ M) (hp : SSet.const fβ = p),
        (eqToIso (congrArg simplicialUndercategory hp.symm)).hom ≫
          simplicialUndercategoryProjection (SSet.const fβ) =
          simplicialUndercategoryProjection p := by
      rintro _ rfl; exact Category.id_comp _
    exact key _ hfβ_eq
  let σ₀ := σ.map (pullback.fst _ eCart ≫ eU_cast.hom)
  have hcomp_M := homMk_edgeOfUndercategoryVertex_comp σ₀
  have hcomp_Arr : homMk ((edgeOfUndercategoryVertex (eU_cast.hom.app (op ⦋0⦌)
      ((pullback.fst _ eCart).app (op ⦋0⦌) u))).map toArr) ≫
      homMk ((σ₀.map (simplicialUndercategoryProjection (SSet.const fβ))).map toArr) =
      homMk ((edgeOfUndercategoryVertex (eU_cast.hom.app (op ⦋0⦌)
        ((pullback.fst _ eCart).app (op ⦋0⦌) v))).map toArr) := by
    have h := congrArg (SSet.mapHomotopyCategory toArr).map hcomp_M
    rw [Functor.map_comp] at h
    exact h
  have hproj_edge : ((σ₀.map (simplicialUndercategoryProjection (SSet.const fβ))).map toArr).edge =
      ((σ.map πU).map (eCart ≫ toArr)).edge := by
    have hnat : (pullback.fst (simplicialUndercategoryProjection (targetPoint ≫ αβ)) eCart ≫
        eU_cast.hom) ≫ simplicialUndercategoryProjection (SSet.const fβ) ≫ toArr =
        πU ≫ eCart ≫ toArr := by
      rw [Category.assoc, ← Category.assoc eU_cast.hom, hproj_cast, ← Category.assoc,
        pullback.condition, Category.assoc]
    exact ConcreteCategory.congr_hom (congr_app hnat (op ⦋1⦌)) σ.edge
  let i₀ := stdSimplex.obj₀Equiv (πU.app (op ⦋0⦌) u)
  let i₁ := stdSimplex.obj₀Equiv (πU.app (op ⦋0⦌) v)
  have hsrc_ord : (stdSimplex.asOrderHom (σ.map πU).edge) 0 = i₀ :=
    congrArg stdSimplex.obj₀Equiv (σ.map πU).src_eq
  have htgt_ord : (stdSimplex.asOrderHom (σ.map πU).edge) 1 = i₁ :=
    congrArg stdSimplex.obj₀Equiv (σ.map πU).tgt_eq
  have hle : i₀ ≤ i₁ := by
    rw [← hsrc_ord, ← htgt_ord]
    exact (stdSimplex.asOrderHom (σ.map πU).edge).monotone (by decide : (0 : Fin 2) ≤ 1)
  have hEdgeCast : ∀ {a a' b b' : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
      (ha : a = a') (hb : b = b') (e : Edge a b),
      homMk (e.ofEq ha hb) = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
        homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
    rintro _ _ _ _ rfl rfl e
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  dsimp only [fiberTransportEvalU0]
  generalize hi₀ : i₀ = a₀ at hle
  generalize hi₁ : i₁ = a₁ at hle
  have hi₀' : stdSimplex.obj₀Equiv ((pullback.snd (simplicialUndercategoryProjection
      (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app (op ⦋0⦌) u) = a₀ := hi₀
  have hi₁' : stdSimplex.obj₀Equiv ((pullback.snd (simplicialUndercategoryProjection
      (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app (op ⦋0⦌) v) = a₁ := hi₁
  fin_cases a₀ <;> fin_cases a₁
  · have hu0 : stdSimplex.obj₀Equiv ((pullback.snd (simplicialUndercategoryProjection
        (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app (op ⦋0⦌) u) = 0 := hi₀'
    have hv0 : stdSimplex.obj₀Equiv ((pullback.snd (simplicialUndercategoryProjection
        (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app (op ⦋0⦌) v) = 0 := hi₁'
    simp only [hu0, hv0, ↓reduceDIte]
    have hdeg : (σ.map πU).edge = (Edge.id (stdSimplex.obj₀Equiv.symm 0)).edge := by
      apply stdSimplex.ext; intro k; fin_cases k
      · exact hsrc_ord.trans hi₀
      · exact htgt_ord.trans hi₁
    apply congrArg (· ≫ homMk (cartesianSquareEdge g_slice b Ph'))
    have hEdgeId {x y z : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (e : Edge x y)
        (he : e.edge = (Edge.id z).edge) :
        ∃ h : x = y, homMk e = eqToHom (congrArg HomotopyCategory.mk h) := by
      have hxz : x = z := by rw [← e.src_eq, he, (Edge.id z).src_eq]
      have hyz : y = z := by rw [← e.tgt_eq, he, (Edge.id z).tgt_eq]
      subst hxz hyz
      exact ⟨rfl, by rw [Edge.ext he, eqToHom_refl, SSet.HomotopyCategory.homMk_id]⟩
    have hid1 : ((σ₀.map (simplicialUndercategoryProjection (SSet.const fβ))).map toArr).edge =
        (Edge.id ((eCart ≫ toArr).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge := by
      rw [hproj_edge, Edge.map_edge, hdeg, ← Edge.map_edge]
      exact congrArg Edge.edge (Edge.map_id _ _)
    obtain ⟨hxy, hhom⟩ := hEdgeId _ hid1
    rw [hEdgeCast, hEdgeCast, hEdgeCast, hEdgeCast, ← hcomp_Arr, hhom]
    simp only [Category.assoc, eqToHom_trans]
    rfl
  · have hu0 : stdSimplex.obj₀Equiv ((pullback.snd (simplicialUndercategoryProjection
        (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app (op ⦋0⦌) u) = 0 := hi₀'
    have hv1 : stdSimplex.obj₀Equiv ((pullback.snd (simplicialUndercategoryProjection
        (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app (op ⦋0⦌) v) = 1 := hi₁'
    simp only [hu0, hv1, ↓reduceDIte, show ¬ ((1 : Fin 2) = 0) by decide]
    have hbase1 : (σ.map πU).edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
      apply stdSimplex.ext; intro k; fin_cases k
      · exact hsrc_ord.trans hi₀
      · exact htgt_ord.trans hi₁
    have hMidEdge : ((σ₀.map (simplicialUndercategoryProjection (SSet.const fβ))).map toArr).edge =
        (cartesianSquareEdge g_slice b Ph').edge := by
      rw [hproj_edge, Edge.map_edge, hbase1]
      change ((eCart ≫ toArr).app (op ⦋1⦌)) (SSet.yonedaEquiv (𝟙 Δ[1])) = _
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      dsimp only [eCart, toArr, cartesianEdgeInTriangle, cartesianSquareEdge]
      rw [pullback.lift_fst]; rfl
    rw [hEdgeCast, hEdgeCast, hEdgeCast, hEdgeCast, ← hcomp_Arr]
    simp only [Category.assoc]
    apply congrArg (eqToHom _ ≫ ·)
    apply congrArg (eqToHom _ ≫ ·)
    apply congrArg (homMk _ ≫ ·)
    rw [eqToHom_trans_assoc, eqToHom_trans]
    have hMidEq : ∀ {a₁ a₂ b₁ b₂ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
        (ha : HomotopyCategory.mk a₁ = HomotopyCategory.mk a₂)
        (hb : HomotopyCategory.mk b₁ = HomotopyCategory.mk b₂)
        (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂),
        e₁.edge = e₂.edge →
        eqToHom ha ≫ homMk e₂ = homMk e₁ ≫ eqToHom hb := by
      intro a₁ a₂ b₁ b₂ ha hb e₁ e₂ he
      have ha' : a₁ = a₂ := by rw [← e₁.src_eq, he, e₂.src_eq]
      have hb' : b₁ = b₂ := by rw [← e₁.tgt_eq, he, e₂.tgt_eq]
      subst ha' hb'
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    exact hMidEq _ _ _ _ hMidEdge
  · exact absurd hle (by decide)
  · have hu1 : stdSimplex.obj₀Equiv ((pullback.snd (simplicialUndercategoryProjection
        (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app (op ⦋0⦌) u) = 1 := hi₀'
    have hv1 : stdSimplex.obj₀Equiv ((pullback.snd (simplicialUndercategoryProjection
        (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app (op ⦋0⦌) v) = 1 := hi₁'
    simp only [hu1, hv1, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceDIte]
    have hdeg : (σ.map πU).edge = (Edge.id (stdSimplex.obj₀Equiv.symm 1)).edge := by
      apply stdSimplex.ext; intro k; fin_cases k
      · exact hsrc_ord.trans hi₀
      · exact htgt_ord.trans hi₁
    have hEdgeId {x y z : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (e : Edge x y)
        (he : e.edge = (Edge.id z).edge) :
        ∃ h : x = y, homMk e = eqToHom (congrArg HomotopyCategory.mk h) := by
      have hxz : x = z := by rw [← e.src_eq, he, (Edge.id z).src_eq]
      have hyz : y = z := by rw [← e.tgt_eq, he, (Edge.id z).tgt_eq]
      subst hxz hyz
      exact ⟨rfl, by rw [Edge.ext he, eqToHom_refl, SSet.HomotopyCategory.homMk_id]⟩
    have hid : ((σ₀.map (simplicialUndercategoryProjection (SSet.const fβ))).map toArr).edge =
        (Edge.id ((eCart ≫ toArr).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).edge := by
      rw [hproj_edge, Edge.map_edge, hdeg, ← Edge.map_edge]
      exact congrArg Edge.edge (Edge.map_id _ _)
    obtain ⟨hxy, hhom⟩ := hEdgeId _ hid
    rw [hEdgeCast, hEdgeCast, hEdgeCast, hEdgeCast, ← hcomp_Arr, hhom]
    simp only [Category.assoc, eqToHom_trans]
    rfl

/-- **Fiberwise comparison theorem for HTT Lemma 7.2.2.25 (Section 2 main result)**:
Given a predicate `Q_arr` on homotopy classes of squares `f_arr ⟶ g` in `h(Fun(Δ¹, C))`, let
`Z'' = componentSubcomplex (compositionSummandOfHomPred (sectionArrow α) g Q_arr) ⊆ Z'`.
If for a vertex `b : Δ[0] ⟶ baseMappingAmbient S Y` with chosen slice pullback `Ph'` along
`fiberTargetEdgeOfVertex b`, a slice predicate `Q_slice` matches `Q_arr` along `postcompCartSquare`
and `summandPrecompositionMap α (SSet.const (Ph'.functor g_slice)) (compositionSummandOfHomPred α _ Q_slice)`
admits a simplicial homotopy inverse, then the strict fiber map of `Z''.ι ≫ θ'` over `b` admits a
simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_fiberSummand_of_sliceSummand [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y)
    (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (Q_arr : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)) → Prop)
    (Q_slice : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice)) → Prop)
    (hmatch : ∀ φ : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
      HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice),
      Q_slice φ ↔ Q_arr (postcompCartSquare α g_slice b Ph' φ))
    (hSlice : HasSimplicialHomotopyInverse
      (summandPrecompositionMap α (SSet.const (Ph'.functor.app (op ⦋0⦌) g_slice))
        (@compositionSummandOfHomPred _ (quasicategory_simplicialOvercategory _)
          α (Ph'.functor.app (op ⦋0⦌) g_slice) Q_slice))) :
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y :=
      overcategoryArrow_app_arrowEndpoint_one Y g_slice
    let Z'' := componentSubcomplex (compositionSummandOfHomPred (sectionArrow α) g Q_arr)
    HasSimplicialHomotopyInverse
      (pullback.lift
        (pullback.fst (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b ≫
          (Z''.ι ≫ arrowPrecompositionMap α g))
        (pullback.snd (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b)
        (by
          rw [Category.assoc, Category.assoc, arrowPrecompositionMap_comp_arrowTargetEvalBase,
            ← Category.assoc Z''.ι, ← Category.assoc (pullback.fst _ _), pullback.condition,
            Category.assoc]) :
        pullback (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b ⟶
          pullback (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y)) := by
  intro g hg₁ Z''
  let g' := Ph'.functor.app (op ⦋0⦌) g_slice
  let M := trianglePullback b
  let : M.Quasicategory := quasicategory_trianglePullback b
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  let αβ := sectionInTriangle α b
  let gβ := targetInTriangle g hg₁ b
  let g'₁ := sliceVertexInTriangle g' b
  let eCart := cartesianEdgeInTriangle g_slice b Ph'
  let pM : M ⟶ (Δ[2] : SSet.{u}) :=
    pullback.snd (arrowEndpoint C 1) (baseTriangleOfVertex b) ≫ arrowTriangleIso.hom
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) (baseTriangleOfVertex b)) :=
    (SSet.innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((SSet.innerFibration_iff _).1 inferInstance))
  let : InnerFibration pM :=
    (SSet.innerFibration_iff _).2
      (innerFibrations.comp_mem _ _ ((SSet.innerFibration_iff _).1 inferInstance)
        (MorphismProperty.of_isIso _ _))
  have hCart : IsCartesianEdge pM eCart := isCartesianEdge_cartesianEdgeInTriangle g_slice b Ph'
  have hBase : eCart ≫ pM = stdSimplex.δ (0 : Fin 3) := cartesianEdgeInTriangle_base g_slice b Ph'
  have hsrc_le : (stdSimplex.obj₀Equiv (SSet.yonedaEquiv ((sourcePoint ≫ αβ) ≫ pM))).val ≤ 1 := by
    have heq : (sourcePoint ≫ αβ) ≫ pM = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
      dsimp only [αβ, pM, sectionInTriangle, arrowTriangleIso]
      rw [Category.assoc, pullback.lift_snd_assoc, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
        Iso.refl_hom, simplicialJoinInl_naturality_assoc,
        ← Category.assoc sourcePoint arrowShapeIso.hom, sourcePoint_arrowShapeIso,
        simplicialJoinStdIso_inl]
      apply stdSimplex_hom_ext_on_vertices
      intro w
      obtain rfl : w = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [heq, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    exact Nat.zero_le 1
  have htgt_le : (stdSimplex.obj₀Equiv (SSet.yonedaEquiv ((targetPoint ≫ αβ) ≫ pM))).val ≤ 1 := by
    have heq : (targetPoint ≫ αβ) ≫ pM = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      dsimp only [αβ, pM, sectionInTriangle, arrowTriangleIso]
      rw [Category.assoc, pullback.lift_snd_assoc, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
        Iso.refl_hom, simplicialJoinInl_naturality_assoc,
        ← Category.assoc targetPoint arrowShapeIso.hom, targetPoint_arrowShapeIso,
        simplicialJoinStdIso_inl]
      apply stdSimplex_hom_ext_on_vertices
      intro w
      obtain rfl : w = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      apply stdSimplex.ext; intro k; fin_cases k; rfl
    rw [heq, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    exact le_rfl
  -- Total spaces over `Δ[1]` along `eCart`: `U` (target), `W` (composition), `V` (source).
  let U := pullback (simplicialUndercategoryProjection (targetPoint ≫ αβ)) eCart
  let W := pullback (simplicialUndercategoryProjection αβ) eCart
  let V := pullback (simplicialUndercategoryProjection (sourcePoint ≫ αβ)) eCart
  let πU : U ⟶ Δ[1] := pullback.snd _ eCart
  let πW : W ⟶ Δ[1] := pullback.snd _ eCart
  let πV : V ⟶ Δ[1] := pullback.snd _ eCart
  have : Fibration πU :=
    fibration_undercategoryProjection_pullback_cartesian pM (targetPoint ≫ αβ) htgt_le eCart hCart hBase
  have : Fibration πV :=
    fibration_undercategoryProjection_pullback_cartesian pM (sourcePoint ≫ αβ) hsrc_le eCart hCart hBase
  let tWU : W ⟶ U :=
    pullback.lift
      (pullback.fst _ _ ≫ simplicialUndercategoryChange αβ targetPoint (𝟙 M) (by rw [Category.comp_id]))
      πW (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]; exact pullback.condition)
  let rWV : W ⟶ V :=
    pullback.lift
      (pullback.fst _ _ ≫ simplicialUndercategoryChange αβ sourcePoint (𝟙 M) (by rw [Category.comp_id]))
      πW (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]; exact pullback.condition)
  have htWU_triv : trivialKanFibrations tWU := by
    have hres : trivialKanFibrations (simplicialUndercategoryChange (r := targetPoint ≫ αβ) αβ
        targetPoint (𝟙 M) (by rw [Category.comp_id])) := by
      have hR : IsRightAnodyne (targetPoint : (Δ[0] : SSet.{u}) ⟶ ArrowShape.{u}) := by
        have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        have h := isRightAnodyne_const_stdSimplex_last.{u} 1
        rw [← hδ] at h
        have he : targetPoint.{u} = stdSimplex.δ (0 : Fin 2) ≫ arrowShapeIso.inv := by
          rw [← targetPoint_arrowShapeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [he]
        intro X Y p hp
        let : HasLiftingProperty (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) p := h p hp
        infer_instance
      exact trivialKanFibrations_simplicialUndercategoryRestrict targetPoint hR αβ
    have hpb : IsPullback tWU (pullback.fst _ _) (pullback.fst _ _)
        (simplicialUndercategoryChange (r := targetPoint ≫ αβ) αβ targetPoint (𝟙 M) (by rw [Category.comp_id])) := by
      have outer : IsPullback (tWU ≫ πU) (pullback.fst _ _) eCart
          (simplicialUndercategoryChange (r := targetPoint ≫ αβ) αβ targetPoint (𝟙 M) (by rw [Category.comp_id]) ≫
            simplicialUndercategoryProjection (targetPoint ≫ αβ)) := by
        rw [pullback.lift_snd, simplicialUndercategoryChange_projection, Category.comp_id]
        exact (IsPullback.of_hasPullback (simplicialUndercategoryProjection αβ) eCart).flip
      exact outer.of_right (pullback.lift_fst _ _ _)
        (IsPullback.of_hasPullback (simplicialUndercategoryProjection (targetPoint ≫ αβ)) eCart).flip
    exact trivialKanFibrations.of_isPullback hpb.flip hres
  have : Fibration tWU := by
    rw [HomotopicalAlgebra.fibration_iff]
    intro _ _ i hi
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    rcases hi with ⟨n, ⟨k⟩⟩
    exact (trivialKanFibrations_eq_rlp_monomorphisms ▸ htWU_triv) (horn (n + 1) k).ι inferInstance
  have : Fibration πW := by
    have hfac : tWU ≫ πU = πW := pullback.lift_snd _ _ _
    rw [← hfac]; infer_instance
  -- Define the homotopy-class classifier `F_U : π₀ U → (f_arr ⟶ g)` via `π₀.lift`.
  let fArr : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ := SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)
  let toArr : M ⟶ (ihom (Δ[1] : SSet.{u})).obj C := pullback.fst (arrowEndpoint C 1) (baseTriangleOfVertex b)
  let fβ : M _⦋0⦌ := SSet.yonedaEquiv (targetPoint ≫ αβ)
  have hfβ_toArr : toArr.app (op ⦋0⦌) fβ = fArr := by
    dsimp only [fβ, fArr, toArr, αβ, sectionInTriangle]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
  have hfβ_eq : SSet.const fβ = targetPoint ≫ αβ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  let eU_cast : simplicialUndercategory (targetPoint ≫ αβ) ≅ simplicialUndercategory (SSet.const fβ) :=
    eqToIso (congrArg simplicialUndercategory hfβ_eq.symm)
  let F_U : π₀ U → (HomotopyCategory.mk fArr ⟶ HomotopyCategory.mk g) :=
    π₀.lift (fiberTransportEvalU0 α g_slice b Ph') (fun _ _ σ ↦ fiberTransportEvalU0_edge α g_slice b Ph' σ)
  let P_W : π₀ W → Prop := fun c ↦ Q_arr (F_U (mapπ₀ tWU c))
  let W'' : SSet.{u} := componentSubcomplex P_W
  have : Fibration ((componentSubcomplex P_W).ι ≫ πW) :=
    fibration_componentSummand πW (componentSubcomplex P_W) (isComponentSummand_componentSubcomplex P_W)
  -- Compare `W''` over `δ 1` (vertex `0`) with `componentSubcomplex P_slice` in `C_{/S}`,
  -- and over `δ 0` (vertex `1`) with `pullback (Z''.ι ≫ ψ') b`.
  let W₀ := pullback ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (1 : Fin 2))
  let W₁ := pullback ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (0 : Fin 2))
  let V₀ := pullback πV (stdSimplex.δ (1 : Fin 2))
  let V₁ := pullback πV (stdSimplex.δ (0 : Fin 2))
  let r'' : W'' ⟶ V := (componentSubcomplex P_W).ι ≫ rWV
  have hr''_π : r'' ≫ πV = (componentSubcomplex P_W).ι ≫ πW := by
    dsimp only [r'', rWV]; rw [Category.assoc, pullback.lift_snd]
  let r₀ : W₀ ⟶ V₀ :=
    pullback.lift (pullback.fst _ _ ≫ r'') (pullback.snd _ _)
      (by rw [Category.assoc, hr''_π, pullback.condition])
  let r₁ : W₁ ⟶ V₁ :=
    pullback.lift (pullback.fst _ _ ≫ r'') (pullback.snd _ _)
      (by rw [Category.assoc, hr''_π, pullback.condition])
  have hi₀_weq : simplicialGeometricWeakEquivalences
      (pullback.fst ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (1 : Fin 2))) :=
    simplicialGeometricWeakEquivalences_pullback_fst_δ_one ((componentSubcomplex P_W).ι ≫ πW)
  have hi₁_weq : simplicialGeometricWeakEquivalences
      (pullback.fst ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (0 : Fin 2))) :=
    simplicialGeometricWeakEquivalences_pullback_fst_δ_zero ((componentSubcomplex P_W).ι ≫ πW)
  have hj₀_weq : simplicialGeometricWeakEquivalences (pullback.fst πV (stdSimplex.δ (1 : Fin 2))) :=
    simplicialGeometricWeakEquivalences_pullback_fst_δ_one πV
  have hj₁_weq : simplicialGeometricWeakEquivalences (pullback.fst πV (stdSimplex.δ (0 : Fin 2))) :=
    simplicialGeometricWeakEquivalences_pullback_fst_δ_zero πV
  -- Identify `r₀ : W₀ ⟶ V₀` with `summandPrecompositionMap α (SSet.const g') P_slice` up to
  -- simplicial homotopy equivalences `sliceToTriangleCompositionMap` and `sliceToTrianglePointMap`.
  let P_slice := compositionSummandOfHomPred α g' Q_slice
  let eW₀ : pullback πW (stdSimplex.δ (1 : Fin 2)) ≅ CompositionSpace αβ g'₁ :=
    pullbackUndercategoryEdgeIso αβ eCart (stdSimplex.δ (1 : Fin 2)) ≪≫
      eqToIso (by rw [δ_one_cartesianEdgeInTriangle])
  let eV₀ : V₀ ≅ simplicialUndercategoryFiber (sourcePoint ≫ αβ) g'₁ :=
    pullbackUndercategoryEdgeIso (sourcePoint ≫ αβ) eCart (stdSimplex.δ (1 : Fin 2)) ≪≫
      eqToIso (by rw [δ_one_cartesianEdgeInTriangle])
  let eW₁ : pullback πW (stdSimplex.δ (0 : Fin 2)) ≅ CompositionSpace αβ gβ :=
    pullbackUndercategoryEdgeIso αβ eCart (stdSimplex.δ (0 : Fin 2)) ≪≫
      eqToIso (by rw [δ_zero_cartesianEdgeInTriangle])
  let eV₁ : V₁ ≅ simplicialUndercategoryFiber (sourcePoint ≫ αβ) gβ :=
    pullbackUndercategoryEdgeIso (sourcePoint ≫ αβ) eCart (stdSimplex.δ (0 : Fin 2)) ≪≫
      eqToIso (by rw [δ_zero_cartesianEdgeInTriangle])
  -- Check `P_W` matches `P_slice` along `sliceToTriangleCompositionMap ≫ eW₀.inv ≫ pullback.fst`.
  have hP₀_iff : ∀ c : π₀ (CompositionSpace α (SSet.const g')),
      P_slice c ↔ P_W (mapπ₀ (sliceToTriangleCompositionMap α g' b ≫ eW₀.inv ≫
        pullback.fst πW (stdSimplex.δ (1 : Fin 2))) c) := by
    intro c
    induction c using π₀.rec with | mk x =>
      let w_comp := (sliceToTriangleCompositionMap α g' b).app (op ⦋0⦌) x
      let w₀ := (eW₀.inv ≫ pullback.fst πW (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) w_comp
      let u₀ := tWU.app (op ⦋0⦌) w₀
      have hπu₀ : πU.app (op ⦋0⦌) u₀ = stdSimplex.obj₀Equiv.symm 0 := by
        have h1 : (eW₀.inv ≫ pullback.fst πW (stdSimplex.δ (1 : Fin 2)) ≫ tWU ≫ πU) =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
          rw [pullback.lift_snd, pullback.condition, ← Category.assoc]
          exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        exact ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) w_comp
      have hF_eq : F_U (mapπ₀ tWU (π₀.mk w₀)) =
          postcompCartSquare α g_slice b Ph'
            (leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv (targetPoint ≫ α))
              (SSet.yonedaEquiv (SSet.const g'))
              (mapπ₀ (terminalComparison α (SSet.const g')) (π₀.mk x)) ≫
              eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const g'))) := by
        rw [mapπ₀_mk]
        change fiberTransportEvalU0 α g_slice b Ph' u₀ = _
        dsimp only [fiberTransportEvalU0]
        have hπu₀' : (pullback.snd (simplicialUndercategoryProjection
            (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app
            (op ⦋0⦌) u₀ = stdSimplex.obj₀Equiv.symm 0 := hπu₀
        simp only [hπu₀', Equiv.apply_symm_apply, ↓reduceDIte]
        dsimp only [postcompCartSquare]
        refine Eq.trans ?_ (Category.assoc (eqToHom _) _ (homMk (cartesianSquareEdge g_slice b Ph')))
        apply congrArg (· ≫ homMk (cartesianSquareEdge g_slice b Ph'))
        let xTgt := (simplicialUndercategoryFiberRestrict α targetPoint (SSet.const g')).app (op ⦋0⦌) x
        rw [leftMappingSpaceComponentsEquiv_terminalComparison_mk α g' x,
          SSet.mapHomotopyCategory_map_homMk]
        have hEqHom : ∀ {a₁ a₂ b : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
            (ha : a₁ = a₂) (e₁ : Edge a₁ b) (e₂ : Edge a₂ b),
            e₁.edge = e₂.edge →
            homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ := by
          rintro _ _ _ rfl e₁ e₂ he
          rw [eqToHom_refl, Category.id_comp, Edge.ext he]
        refine hEqHom (by
          change SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) =
            (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (SSet.yonedaEquiv (targetPoint ≫ α))
          rw [sectionArrow, ← Category.assoc, SSet.yonedaEquiv_comp]) _ _ ?_
        change toArr.app (op ⦋1⦌) (SSet.yonedaEquiv (arrowShapeIso.inv ≫
            (simplicialUndercategoryVertexEquiv (SSet.const fβ)
              (eU_cast.hom.app (op ⦋0⦌) ((pullback.fst _ eCart).app (op ⦋0⦌) u₀))).val)) =
          (overcategoryArrow (SSet.const S)).app (op ⦋1⦌) (SSet.yonedaEquiv (arrowShapeIso.inv ≫
            (simplicialUndercategoryVertexEquiv (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
              ((pullback.fst _ (SSet.const g')).app (op ⦋0⦌)
                ((eqToIso (congrArg (fun p ↦ simplicialUndercategoryFiber p (SSet.const g'))
                  (show SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) = targetPoint ≫ α by
                    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]).symm)).hom.app
                  (op ⦋0⦌) xTgt))).val))
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
        congr 1
        rw [Category.assoc, Category.assoc]
        congr 1
        -- Unwind `u₀` back to `xTgt` through `sliceToTriangleCompositionMap_comp_restrict`!
        have hu₀_eq : (pullback.fst _ eCart).app (op ⦋0⦌) u₀ =
            (pullback.fst _ (sliceVertexInTriangle g' b)).app (op ⦋0⦌)
              ((sliceToTrianglePointMap α targetPoint g' b).app (op ⦋0⦌) xTgt) := by
          have hfac : sliceToTriangleCompositionMap α g' b ≫ eW₀.inv ≫
              pullback.fst πW (stdSimplex.δ (1 : Fin 2)) ≫ tWU ≫ pullback.fst _ eCart =
              simplicialUndercategoryFiberRestrict α targetPoint (SSet.const g') ≫
                sliceToTrianglePointMap α targetPoint g' b ≫
                pullback.fst _ (sliceVertexInTriangle g' b) := by
            rw [pullback.lift_fst]
            have hfst : eW₀.inv ≫ pullback.fst πW (stdSimplex.δ (1 : Fin 2)) ≫
                pullback.fst (simplicialUndercategoryProjection αβ) eCart =
                pullback.fst (simplicialUndercategoryProjection αβ) g'₁ := by
              rw [Iso.inv_comp_eq]
              dsimp only [eW₀]
              rw [Iso.trans_hom, Category.assoc]
              have key : ∀ (v : (Δ[0] : SSet.{u}) ⟶ M) (hv : stdSimplex.δ (1 : Fin 2) ≫ eCart = v),
                  (pullbackUndercategoryEdgeIso αβ eCart (stdSimplex.δ (1 : Fin 2))).hom ≫
                    (eqToIso (congrArg (simplicialUndercategoryFiber αβ) hv)).hom ≫
                    pullback.fst (simplicialUndercategoryProjection αβ) v =
                  pullback.fst πW (stdSimplex.δ (1 : Fin 2)) ≫
                    pullback.fst (simplicialUndercategoryProjection αβ) eCart := by
                rintro _ rfl
                simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp,
                  pullbackUndercategoryEdgeIso_hom_fst]
                rfl
              exact (key g'₁ (δ_one_cartesianEdgeInTriangle g_slice b Ph')).symm
            rw [← Category.assoc (eW₀.inv), ← Category.assoc (eW₀.inv ≫ _), Category.assoc eW₀.inv,
              hfst, ← simplicialUndercategoryFiberChange_fst, ← Category.assoc]
            change (sliceToTriangleCompositionMap α g' b ≫
                simplicialUndercategoryFiberRestrict (sectionInTriangle α b) targetPoint
                  (sliceVertexInTriangle g' b)) ≫ pullback.fst _ _ = _
            rw [sliceToTriangleCompositionMap_comp_restrict, Category.assoc]
          exact ConcreteCategory.congr_hom (congr_app hfac (op ⦋0⦌)) x
        rw [hu₀_eq]
        have h1 : SSet.yonedaEquiv.symm ((eU_cast.hom.app (op ⦋0⦌)
            ((pullback.fst _ (sliceVertexInTriangle g' b)).app (op ⦋0⦌)
              ((sliceToTrianglePointMap α targetPoint g' b).app (op ⦋0⦌) xTgt)))) =
            SSet.yonedaEquiv.symm xTgt ≫ sliceToTrianglePointMap α targetPoint g' b ≫
              pullback.fst _ (sliceVertexInTriangle g' b) ≫ eU_cast.hom := by
          rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
            ← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc]
        rw [simplicialUndercategoryVertexEquiv_apply_val, h1,
          simplicialUndercategoryVertexEquiv_apply_val]
        have h2 : (simplicialUndercategoryHomEquiv (SSet.const fβ) Δ[0]
            (SSet.yonedaEquiv.symm xTgt ≫ sliceToTrianglePointMap α targetPoint g' b ≫
              pullback.fst _ (sliceVertexInTriangle g' b) ≫ eU_cast.hom)).val ≫ toArr =
            (simplicialUndercategoryHomEquiv (targetPoint ≫ α) Δ[0]
              (SSet.yonedaEquiv.symm xTgt ≫ pullback.fst _ (SSet.const g'))).val ≫
              overcategoryArrow (SSet.const S) := by
          have hcast : ∀ (p : (Δ[0] : SSet.{u}) ⟶ M) (hp : SSet.const fβ = p) (m : Δ[0] ⟶ simplicialUndercategory p),
              (simplicialUndercategoryHomEquiv (SSet.const fβ) Δ[0]
                (m ≫ (eqToIso (congrArg simplicialUndercategory hp.symm)).hom)).val =
              (simplicialUndercategoryHomEquiv p Δ[0] m).val := by
            rintro _ rfl m; simp
          rw [← Category.assoc, ← Category.assoc, hcast (targetPoint ≫ αβ) hfβ_eq]
          dsimp only [sliceToTrianglePointMap, fixedTargetToTrianglePointIso, toArr]
          rw [Category.assoc, Category.assoc, ← Category.assoc (SSet.yonedaEquiv.symm xTgt),
            simplicialUndercategoryHomEquiv_naturality, Category.assoc,
            fixedTargetToTrianglePointToFun_fst, ← Category.assoc,
            ← simplicialUndercategoryHomEquiv_naturality, Category.assoc,
            simplicialUndercategoryFiberChange_fst,
            ← Category.assoc (SSet.yonedaEquiv.symm xTgt) (pullback.fst _ _),
            simplicialUndercategoryHomEquiv_change]
          simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
            overcategoryArrow]
        have h3 : (simplicialUndercategoryHomEquiv (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) Δ[0]
            (SSet.yonedaEquiv.symm ((pullback.fst _ (SSet.const g')).app (op ⦋0⦌)
              ((eqToIso (congrArg (fun p ↦ simplicialUndercategoryFiber p (SSet.const g'))
                (show SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) = targetPoint ≫ α by
                  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]).symm)).hom.app
                (op ⦋0⦌) xTgt)))).val =
            (simplicialUndercategoryHomEquiv (targetPoint ≫ α) Δ[0]
              (SSet.yonedaEquiv.symm xTgt ≫ pullback.fst _ (SSet.const g'))).val := by
          have key : ∀ (p : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const S))
              (hp : SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) = p)
              (z : (simplicialUndercategoryFiber p (SSet.const g')) _⦋0⦌),
              (simplicialUndercategoryHomEquiv (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) Δ[0]
                (SSet.yonedaEquiv.symm ((pullback.fst _ (SSet.const g')).app (op ⦋0⦌)
                  ((eqToIso (congrArg (fun q ↦ simplicialUndercategoryFiber q (SSet.const g'))
                    hp.symm)).hom.app (op ⦋0⦌) z)))).val =
              (simplicialUndercategoryHomEquiv p Δ[0]
                (SSet.yonedaEquiv.symm z ≫ pullback.fst _ (SSet.const g'))).val := by
            rintro _ rfl z
            simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, types_id_apply,
              ← SSet.yonedaEquiv_symm_comp]
          exact key (targetPoint ≫ α)
            (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]) xTgt
        rw [h3]
        exact h2
      change P_slice (π₀.mk x) ↔ Q_arr (F_U (mapπ₀ tWU (mapπ₀ _ (π₀.mk x))))
      rw [mapπ₀_comp_apply, mapπ₀_mk, mapπ₀_mk]
      change P_slice (π₀.mk x) ↔ Q_arr (F_U (mapπ₀ tWU (π₀.mk w₀)))
      rw [hF_eq]
      exact hmatch _
  -- Check `P_W` matches `Z''` along `(fiberAmbientIso α g hg₁ b).hom ≫ eW₁.inv ≫ pullback.fst`.
  have hP₁_iff : ∀ c : π₀ (pullback (arrowTargetEvalAmbient α g hg₁) b),
      compositionSummandOfHomPred (sectionArrow α) g Q_arr
        (mapπ₀ (pullback.fst (arrowTargetEvalAmbient α g hg₁) b) c) ↔
      P_W (mapπ₀ ((fiberAmbientIso α g hg₁ b).hom ≫ eW₁.inv ≫
        pullback.fst πW (stdSimplex.δ (0 : Fin 2))) c) := by
    intro c
    induction c using π₀.rec with | mk x =>
      let w_comp := (fiberAmbientIso α g hg₁ b).hom.app (op ⦋0⦌) x
      let w₁ := (eW₁.inv ≫ pullback.fst πW (stdSimplex.δ (0 : Fin 2))).app (op ⦋0⦌) w_comp
      let u₁ := tWU.app (op ⦋0⦌) w₁
      have hπu₁ : πU.app (op ⦋0⦌) u₁ = stdSimplex.obj₀Equiv.symm 1 := by
        have h1 : (eW₁.inv ≫ pullback.fst πW (stdSimplex.δ (0 : Fin 2)) ≫ tWU ≫ πU) =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
          rw [pullback.lift_snd, pullback.condition, ← Category.assoc]
          exact congrArg (· ≫ stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        exact ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) w_comp
      have hF_eq : F_U (mapπ₀ tWU (π₀.mk w₁)) =
          leftMappingSpaceComponentsEquiv fArr (SSet.yonedaEquiv (SSet.const g))
            (mapπ₀ (terminalComparison (sectionArrow α) (SSet.const g))
              (mapπ₀ (pullback.fst (arrowTargetEvalAmbient α g hg₁) b) (π₀.mk x))) ≫
            eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const g)) := by
        rw [mapπ₀_mk, mapπ₀_mk]
        change fiberTransportEvalU0 α g_slice b Ph' u₁ = _
        dsimp only [fiberTransportEvalU0]
        have hπu₁' : (pullback.snd (simplicialUndercategoryProjection
            (targetPoint ≫ sectionInTriangle α b)) (cartesianEdgeInTriangle g_slice b Ph')).app
            (op ⦋0⦌) u₁ = stdSimplex.obj₀Equiv.symm 1 := hπu₁
        simp only [hπu₁', Equiv.apply_symm_apply, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceDIte]
        let xArr := (pullback.fst (arrowTargetEvalAmbient α g hg₁) b).app (op ⦋0⦌) x
        let xTgt := (simplicialUndercategoryFiberRestrict (sectionArrow α) targetPoint (SSet.const g)).app
          (op ⦋0⦌) xArr
        rw [leftMappingSpaceComponentsEquiv_terminalComparison_mk (sectionArrow α) g xArr]
        apply congrArg homMk
        apply Edge.ext
        change toArr.app (op ⦋1⦌) (SSet.yonedaEquiv (arrowShapeIso.inv ≫
            (simplicialUndercategoryVertexEquiv (SSet.const fβ)
              (eU_cast.hom.app (op ⦋0⦌) ((pullback.fst _ eCart).app (op ⦋0⦌) u₁))).val)) =
          SSet.yonedaEquiv (arrowShapeIso.inv ≫
            (simplicialUndercategoryVertexEquiv (SSet.const fArr)
              ((pullback.fst _ (SSet.const g)).app (op ⦋0⦌)
                ((eqToIso (congrArg (fun p ↦ simplicialUndercategoryFiber p (SSet.const g))
                  (show SSet.const fArr = targetPoint ≫ sectionArrow α by
                    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]).symm)).hom.app
                  (op ⦋0⦌) xTgt))).val)
        rw [← SSet.yonedaEquiv_comp]
        congr 1
        rw [Category.assoc]
        congr 1
        have hu₁_eq : (simplicialUndercategoryHomEquiv (SSet.const fβ) Δ[0]
            (SSet.yonedaEquiv.symm (eU_cast.hom.app (op ⦋0⦌) ((pullback.fst _ eCart).app (op ⦋0⦌) u₁)))).val ≫
            toArr =
            (simplicialUndercategoryHomEquiv (targetPoint ≫ sectionArrow α) Δ[0]
              (SSet.yonedaEquiv.symm xTgt ≫ pullback.fst _ (SSet.const g))).val := by
          have hcast : ∀ (p : (Δ[0] : SSet.{u}) ⟶ M) (hp : SSet.const fβ = p) (m : Δ[0] ⟶ simplicialUndercategory p),
              (simplicialUndercategoryHomEquiv (SSet.const fβ) Δ[0]
                (m ≫ (eqToIso (congrArg simplicialUndercategory hp.symm)).hom)).val =
              (simplicialUndercategoryHomEquiv p Δ[0] m).val := by
            rintro _ rfl m; simp
          rw [← SSet.yonedaEquiv_symm_comp, hcast (targetPoint ≫ αβ) hfβ_eq]
          have hfac : (fiberAmbientIso α g hg₁ b).hom ≫ eW₁.inv ≫
              pullback.fst πW (stdSimplex.δ (0 : Fin 2)) ≫ tWU ≫ pullback.fst _ eCart =
              (fiberAmbientIso α g hg₁ b).hom ≫
                pullback.fst (simplicialUndercategoryProjection αβ) gβ ≫
                simplicialUndercategoryChange (r := targetPoint ≫ αβ) αβ targetPoint (𝟙 M) (by rw [Category.comp_id]) := by
            rw [pullback.lift_fst]
            congr 1
            have hfst : eW₁.inv ≫ pullback.fst πW (stdSimplex.δ (0 : Fin 2)) ≫
                pullback.fst (simplicialUndercategoryProjection αβ) eCart =
                pullback.fst (simplicialUndercategoryProjection αβ) gβ := by
              rw [Iso.inv_comp_eq]
              dsimp only [eW₁]
              rw [Iso.trans_hom, Category.assoc]
              have key : ∀ (v : (Δ[0] : SSet.{u}) ⟶ M) (hv : stdSimplex.δ (0 : Fin 2) ≫ eCart = v),
                  (pullbackUndercategoryEdgeIso αβ eCart (stdSimplex.δ (0 : Fin 2))).hom ≫
                    (eqToIso (congrArg (simplicialUndercategoryFiber αβ) hv)).hom ≫
                    pullback.fst (simplicialUndercategoryProjection αβ) v =
                  pullback.fst πW (stdSimplex.δ (0 : Fin 2)) ≫
                    pullback.fst (simplicialUndercategoryProjection αβ) eCart := by
                rintro _ rfl
                simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp,
                  pullbackUndercategoryEdgeIso_hom_fst]
                rfl
              exact (key gβ (δ_zero_cartesianEdgeInTriangle g_slice b Ph')).symm
            rw [← Category.assoc (eW₁.inv), ← Category.assoc (eW₁.inv ≫ _), Category.assoc eW₁.inv, hfst]
          have hu₁_pt : SSet.yonedaEquiv.symm ((pullback.fst _ eCart).app (op ⦋0⦌) u₁) =
              SSet.yonedaEquiv.symm x ≫ (fiberAmbientIso α g hg₁ b).hom ≫
                pullback.fst (simplicialUndercategoryProjection αβ) gβ ≫
                simplicialUndercategoryChange (r := targetPoint ≫ αβ) αβ targetPoint (𝟙 M) (by rw [Category.comp_id]) := by
            dsimp only [u₁, w₁, w_comp]
            simp only [← SSet.yonedaEquiv_symm_comp, Category.assoc]
            exact congrArg (SSet.yonedaEquiv.symm x ≫ ·) hfac
          rw [hu₁_pt, ← Category.assoc, ← Category.assoc, simplicialUndercategoryHomEquiv_change,
            Category.comp_id]
          dsimp only [fiberAmbientIso, toArr]
          rw [Category.assoc (SSet.yonedaEquiv.symm x), simplicialUndercategoryHomEquiv_naturality,
            Category.assoc, Category.assoc, fiberAmbientToFun_fst,
            ← simplicialUndercategoryHomEquiv_naturality]
          dsimp only [xTgt, xArr]
          rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
            simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_fst,
            ← Category.assoc _ (pullback.fst _ _) (simplicialUndercategoryChange _ _ _ _),
            simplicialUndercategoryHomEquiv_change, Category.comp_id, Category.assoc]
        have h3 : (simplicialUndercategoryHomEquiv (SSet.const fArr) Δ[0]
            (SSet.yonedaEquiv.symm ((pullback.fst _ (SSet.const g)).app (op ⦋0⦌)
              ((eqToIso (congrArg (fun p ↦ simplicialUndercategoryFiber p (SSet.const g))
                (show SSet.const fArr = targetPoint ≫ sectionArrow α by
                  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]).symm)).hom.app
                (op ⦋0⦌) xTgt)))).val =
            (simplicialUndercategoryHomEquiv (targetPoint ≫ sectionArrow α) Δ[0]
              (SSet.yonedaEquiv.symm xTgt ≫ pullback.fst _ (SSet.const g))).val := by
          have key : ∀ (p : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
              (hp : SSet.const fArr = p)
              (z : (simplicialUndercategoryFiber p (SSet.const g)) _⦋0⦌),
              (simplicialUndercategoryHomEquiv (SSet.const fArr) Δ[0]
                (SSet.yonedaEquiv.symm ((pullback.fst _ (SSet.const g)).app (op ⦋0⦌)
                  ((eqToIso (congrArg (fun q ↦ simplicialUndercategoryFiber q (SSet.const g))
                    hp.symm)).hom.app (op ⦋0⦌) z)))).val =
              (simplicialUndercategoryHomEquiv p Δ[0]
                (SSet.yonedaEquiv.symm z ≫ pullback.fst _ (SSet.const g))).val := by
            rintro _ rfl z
            simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, types_id_apply,
              ← SSet.yonedaEquiv_symm_comp]
          exact key (targetPoint ≫ sectionArrow α)
            (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]) xTgt
        rw [simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryVertexEquiv_apply_val,
          h3]
        exact hu₁_eq
      change compositionSummandOfHomPred (sectionArrow α) g Q_arr _ ↔
        Q_arr (F_U (mapπ₀ tWU (mapπ₀ _ (π₀.mk x))))
      rw [mapπ₀_comp_apply, mapπ₀_mk, mapπ₀_mk]
      change compositionSummandOfHomPred (sectionArrow α) g Q_arr _ ↔ Q_arr (F_U (mapπ₀ tWU (π₀.mk w₁)))
      rw [hF_eq]
      rfl
  -- Now transport `simplicialGeometricWeakEquivalences` across the 3 commuting squares!
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]; infer_instance
  -- Step A: `r₀ : W₀ ⟶ V₀` is a weak homotopy equivalence (from `hSlice` + `sliceToTriangle*`).
  let f₀ : (componentSubcomplex P_slice : SSet.{u}) ⟶ W₀ :=
    componentSubcomplexMap (sliceToTriangleCompositionMap α g' b ≫ eW₀.inv) P_slice
      (fun c ↦ P_W (mapπ₀ (pullback.fst πW (stdSimplex.δ (1 : Fin 2))) c))
      (fun c hc ↦ by
        rw [← mapπ₀_comp_apply, Category.assoc]
        exact (hP₀_iff c).1 hc) ≫
      (pullbackComponentSummandIso πW P_W (stdSimplex.δ (1 : Fin 2))).inv
  let g₀ : leftMappingSpace (SSet.yonedaEquiv (sourcePoint ≫ α)) (SSet.yonedaEquiv (SSet.const g')) ⟶ V₀ :=
    (pointFiberIso _ _).inv ≫ sliceToTrianglePointMap α sourcePoint g' b ≫ eV₀.inv
  have hsq₀ : f₀ ≫ r₀ = summandPrecompositionMap α (SSet.const g') P_slice ≫ g₀ := by
    apply (cancel_mono eV₀.hom).1
    rw [Category.assoc, Category.assoc]
    have hr₀_eV : r₀ ≫ eV₀.hom =
        (pullbackComponentSummandIso πW P_W (stdSimplex.δ (1 : Fin 2))).hom ≫
          (componentSubcomplex _).ι ≫ eW₀.hom ≫
          simplicialUndercategoryFiberRestrict αβ sourcePoint g'₁ := by
      apply pullback.hom_ext
      · dsimp only [eV₀, eW₀, r₀, r'', rWV]
        simp only [Iso.trans_hom, Category.assoc]
        have key : ∀ (v : (Δ[0] : SSet.{u}) ⟶ M) (hv : stdSimplex.δ (1 : Fin 2) ≫ eCart = v),
            pullback.lift (pullback.fst ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (1 : Fin 2)) ≫
              (componentSubcomplex P_W).ι ≫
              pullback.lift (pullback.fst (simplicialUndercategoryProjection αβ) eCart ≫
                simplicialUndercategoryChange αβ sourcePoint (𝟙 M) (by rw [Category.comp_id]))
                πW (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]; exact pullback.condition))
              (pullback.snd ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (1 : Fin 2)))
              (by rw [Category.assoc, Category.assoc, pullback.lift_snd]; exact pullback.condition) ≫
              (pullbackUndercategoryEdgeIso (sourcePoint ≫ αβ) eCart (stdSimplex.δ (1 : Fin 2))).hom ≫
              (eqToIso (congrArg (simplicialUndercategoryFiber (sourcePoint ≫ αβ)) hv)).hom ≫
              pullback.fst (simplicialUndercategoryProjection (sourcePoint ≫ αβ)) v =
            (pullbackComponentSummandIso πW P_W (stdSimplex.δ (1 : Fin 2))).hom ≫
              (componentSubcomplex _).ι ≫
              (pullbackUndercategoryEdgeIso αβ eCart (stdSimplex.δ (1 : Fin 2))).hom ≫
              (eqToIso (congrArg (simplicialUndercategoryFiber αβ) hv)).hom ≫
              simplicialUndercategoryFiberRestrict αβ sourcePoint v ≫
              pullback.fst (simplicialUndercategoryProjection (sourcePoint ≫ αβ)) v := by
          rintro _ rfl
          simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp,
            pullbackUndercategoryEdgeIso_hom_fst,
            simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_fst]
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
            pullback.lift_fst,
            ← Category.assoc ((pullbackUndercategoryEdgeIso αβ eCart (stdSimplex.δ (1 : Fin 2))).hom),
            pullbackUndercategoryEdgeIso_hom_fst, Category.assoc]
          have hι := pullbackComponentSummandIso_hom_ι_fst πW P_W (stdSimplex.δ (1 : Fin 2))
          have hR : (pullbackComponentSummandIso πW P_W (stdSimplex.δ (1 : Fin 2))).hom ≫
              (componentSubcomplex _).ι ≫ pullback.fst πW (stdSimplex.δ (1 : Fin 2)) ≫
              pullback.fst (simplicialUndercategoryProjection αβ) eCart ≫
              simplicialUndercategoryChange αβ sourcePoint (𝟙 M) (by rw [Category.comp_id]) =
              ((pullbackComponentSummandIso πW P_W (stdSimplex.δ (1 : Fin 2))).hom ≫
                (componentSubcomplex _).ι ≫ pullback.fst πW (stdSimplex.δ (1 : Fin 2))) ≫
              pullback.fst (simplicialUndercategoryProjection αβ) eCart ≫
              simplicialUndercategoryChange αβ sourcePoint (𝟙 M) (by rw [Category.comp_id]) := by
            simp only [Category.assoc]
          rw [hR, hι, Category.assoc]
        exact key g'₁ (δ_one_cartesianEdgeInTriangle g_slice b Ph')
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hr₀_eV]
    dsimp only [f₀, g₀, summandPrecompositionMap, precompositionMap]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [← Category.assoc (componentSubcomplexMap _ _ _ _),
      LeanFormalizations.Quasicategories.componentSubcomplexMap_ι, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← sliceToTriangleCompositionMap_comp_restrict α sourcePoint g' b]
  have hf₀_weq : simplicialGeometricWeakEquivalences f₀ := by
    let : (CompositionSpace α (SSet.const g')).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    let : (CompositionSpace αβ g'₁).KanComplex :=
      kanComplex_simplicialUndercategoryFiber _ _
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : (pullback πW (stdSimplex.δ (1 : Fin 2))).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_of_fibration _) _
    have hcomp_inv : HasSimplicialHomotopyInverse (sliceToTriangleCompositionMap α g' b ≫ eW₀.inv) := by
      exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (by
        rw [Functor.map_comp]
        have : IsIso (toKanHomotopyCategory.map (sliceToTriangleCompositionMap α g' b)) :=
          (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
            (hasSimplicialHomotopyInverse_sliceToTriangleCompositionMap α g' b)
        infer_instance)
    have hsub_inv : HasSimplicialHomotopyInverse
        (componentSubcomplexMap (sliceToTriangleCompositionMap α g' b ≫ eW₀.inv) P_slice
          (fun c ↦ P_W (mapπ₀ (pullback.fst πW (stdSimplex.δ (1 : Fin 2))) c))
          (fun c hc ↦ by
            rw [← mapπ₀_comp_apply, Category.assoc]
            exact (hP₀_iff c).1 hc)) :=
      hasSimplicialHomotopyInverse_componentSubcomplexMap _ _ _
        (fun c ↦ by
          simpa only [← mapπ₀_comp_apply, Category.assoc] using hP₀_iff c) hcomp_inv
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hsub_inv)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  have hg₀_weq : simplicialGeometricWeakEquivalences g₀ :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse
          (hasSimplicialHomotopyInverse_sliceToTrianglePointMap α sourcePoint g' b))
        (simplicialGeometricWeakEquivalences.of_isIso _))
  have hr₀_weq : simplicialGeometricWeakEquivalences r₀ :=
    (simplicialGeometricWeakEquivalences.precomp_iff f₀ r₀ hf₀_weq).1
      (hsq₀ ▸ simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hSlice) hg₀_weq)
  -- Step B: Transport `r₀` across `W'' ⟶ V` to `r₁ : W₁ ⟶ V₁` via `i₀, j₀, i₁, j₁`.
  have hr''_weq : simplicialGeometricWeakEquivalences r'' := by
    have hcomm₀ : pullback.fst ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (1 : Fin 2)) ≫ r'' =
        r₀ ≫ pullback.fst πV (stdSimplex.δ (1 : Fin 2)) := (pullback.lift_fst _ _ _).symm
    exact (simplicialGeometricWeakEquivalences.precomp_iff _ r'' hi₀_weq).1
      (hcomm₀ ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hr₀_weq hj₀_weq)
  have hr₁_weq : simplicialGeometricWeakEquivalences r₁ := by
    have hcomm₁ : r₁ ≫ pullback.fst πV (stdSimplex.δ (0 : Fin 2)) =
        pullback.fst ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (0 : Fin 2)) ≫ r'' :=
      pullback.lift_fst _ _ _
    exact (simplicialGeometricWeakEquivalences.postcomp_iff r₁ _ hj₁_weq).1
      (hcomm₁ ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hi₁_weq hr''_weq)
  -- Step C: Identify `r₁ : W₁ ⟶ V₁` strictly with the target strict fiber map via `fiberAmbientIso`
  -- and `fiberBaseIso`!
  let f₁ : pullback (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b ≅ W₁ :=
    pullbackComponentSummandIso (arrowTargetEvalAmbient α g hg₁)
      (compositionSummandOfHomPred (sectionArrow α) g Q_arr) b ≪≫
    { hom := componentSubcomplexMap ((fiberAmbientIso α g hg₁ b).hom ≫ eW₁.inv) _ _
        (fun c hc ↦ by
          rw [← mapπ₀_comp_apply, Category.assoc]
          exact (hP₁_iff c).1 hc)
      inv := componentSubcomplexMap (eW₁.hom ≫ (fiberAmbientIso α g hg₁ b).inv) _ _
        (fun c hc ↦ by
          have h1 := (hP₁_iff (mapπ₀ (eW₁.hom ≫ (fiberAmbientIso α g hg₁ b).inv) c)).2
          apply h1
          rwa [← mapπ₀_comp_apply, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc])
      hom_inv_id := (cancel_mono (componentSubcomplex _).ι).1 (by
        rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
          Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp])
      inv_hom_id := (cancel_mono (componentSubcomplex _).ι).1 (by
        rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
          Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]) } ≪≫
    (pullbackComponentSummandIso πW P_W (stdSimplex.δ (0 : Fin 2))).symm
  let g₁ : pullback (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y) ≅ V₁ :=
    fiberBaseIso α g hg₁ b ≪≫ eV₁.symm
  let fibMap : pullback (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b ⟶
      pullback (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y) :=
    pullback.lift
      (pullback.fst (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b ≫
        (Z''.ι ≫ arrowPrecompositionMap α g))
      (pullback.snd (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b)
      (by
        rw [Category.assoc, Category.assoc, arrowPrecompositionMap_comp_arrowTargetEvalBase,
          ← Category.assoc Z''.ι, ← Category.assoc (pullback.fst _ _), pullback.condition,
          Category.assoc])
  have hsq₁ : f₁.hom ≫ r₁ = fibMap ≫ g₁.hom := by
    apply (cancel_mono eV₁.hom).1
    rw [Category.assoc, Category.assoc]
    have hr₁_eV : r₁ ≫ eV₁.hom =
        (pullbackComponentSummandIso πW P_W (stdSimplex.δ (0 : Fin 2))).hom ≫
          (componentSubcomplex _).ι ≫ eW₁.hom ≫
          simplicialUndercategoryFiberRestrict αβ sourcePoint gβ := by
      apply pullback.hom_ext
      · dsimp only [eV₁, eW₁, r₁, r'', rWV]
        simp only [Iso.trans_hom, Category.assoc]
        have key : ∀ (v : (Δ[0] : SSet.{u}) ⟶ M) (hv : stdSimplex.δ (0 : Fin 2) ≫ eCart = v),
            pullback.lift (pullback.fst ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (0 : Fin 2)) ≫
              (componentSubcomplex P_W).ι ≫
              pullback.lift (pullback.fst (simplicialUndercategoryProjection αβ) eCart ≫
                simplicialUndercategoryChange αβ sourcePoint (𝟙 M) (by rw [Category.comp_id]))
                πW (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]; exact pullback.condition))
              (pullback.snd ((componentSubcomplex P_W).ι ≫ πW) (stdSimplex.δ (0 : Fin 2)))
              (by rw [Category.assoc, Category.assoc, pullback.lift_snd]; exact pullback.condition) ≫
              (pullbackUndercategoryEdgeIso (sourcePoint ≫ αβ) eCart (stdSimplex.δ (0 : Fin 2))).hom ≫
              (eqToIso (congrArg (simplicialUndercategoryFiber (sourcePoint ≫ αβ)) hv)).hom ≫
              pullback.fst (simplicialUndercategoryProjection (sourcePoint ≫ αβ)) v =
            (pullbackComponentSummandIso πW P_W (stdSimplex.δ (0 : Fin 2))).hom ≫
              (componentSubcomplex _).ι ≫
              (pullbackUndercategoryEdgeIso αβ eCart (stdSimplex.δ (0 : Fin 2))).hom ≫
              (eqToIso (congrArg (simplicialUndercategoryFiber αβ) hv)).hom ≫
              simplicialUndercategoryFiberRestrict αβ sourcePoint v ≫
              pullback.fst (simplicialUndercategoryProjection (sourcePoint ≫ αβ)) v := by
          rintro _ rfl
          simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp,
            pullbackUndercategoryEdgeIso_hom_fst,
            simplicialUndercategoryFiberRestrict, simplicialUndercategoryFiberChange_fst]
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
            pullback.lift_fst,
            ← Category.assoc ((pullbackUndercategoryEdgeIso αβ eCart (stdSimplex.δ (0 : Fin 2))).hom),
            pullbackUndercategoryEdgeIso_hom_fst, Category.assoc]
          have hι := pullbackComponentSummandIso_hom_ι_fst πW P_W (stdSimplex.δ (0 : Fin 2))
          have hR : (pullbackComponentSummandIso πW P_W (stdSimplex.δ (0 : Fin 2))).hom ≫
              (componentSubcomplex _).ι ≫ pullback.fst πW (stdSimplex.δ (0 : Fin 2)) ≫
              pullback.fst (simplicialUndercategoryProjection αβ) eCart ≫
              simplicialUndercategoryChange αβ sourcePoint (𝟙 M) (by rw [Category.comp_id]) =
              ((pullbackComponentSummandIso πW P_W (stdSimplex.δ (0 : Fin 2))).hom ≫
                (componentSubcomplex _).ι ≫ pullback.fst πW (stdSimplex.δ (0 : Fin 2))) ≫
              pullback.fst (simplicialUndercategoryProjection αβ) eCart ≫
              simplicialUndercategoryChange αβ sourcePoint (𝟙 M) (by rw [Category.comp_id]) := by
            simp only [Category.assoc]
          rw [hR, hι, Category.assoc]
        exact key gβ (δ_zero_cartesianEdgeInTriangle g_slice b Ph')
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hr₁_eV]
    dsimp only [f₁, g₁, fibMap, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (componentSubcomplexMap _ _ _ _),
      LeanFormalizations.Quasicategories.componentSubcomplexMap_ι, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, fiberAmbientIso_comp_restrict α g hg₁ b]
    conv_lhs => rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        ← Category.assoc _ (pullback.fst _ _)]
      have hι : (pullbackComponentSummandIso (arrowTargetEvalAmbient α g hg₁)
          (compositionSummandOfHomPred (sectionArrow α) g Q_arr) b).hom ≫
          (componentSubcomplex _).ι ≫ pullback.fst (arrowTargetEvalAmbient α g hg₁) b =
          pullback.fst (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b ≫ Z''.ι :=
        pullbackComponentSummandIso_hom_ι_fst (arrowTargetEvalAmbient α g hg₁)
          (compositionSummandOfHomPred (sectionArrow α) g Q_arr) b
      rw [← Category.assoc, hι, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hFib_weq : simplicialGeometricWeakEquivalences fibMap :=
    (simplicialGeometricWeakEquivalences.postcomp_iff fibMap g₁.hom
      (simplicialGeometricWeakEquivalences.of_isIso _)).1
      (hsq₁ ▸ simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hr₁_weq)
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : Fibration (arrowTargetEvalAmbient α g hg₁) := fibration_arrowTargetEvalAmbient α g hg₁
  have : Fibration (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) :=
    fibration_componentSummand (arrowTargetEvalAmbient α g hg₁) Z''
      (isComponentSummand_componentSubcomplex _)
  have : Fibration (arrowTargetEvalBase α g hg₁) := fibration_arrowTargetEvalBase α g hg₁
  have : (pullback (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) b).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_of_fibration _) b
  have : (pullback (arrowTargetEvalBase α g hg₁) (b ≫ baseIdRestriction S Y)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_of_fibration _) (b ≫ baseIdRestriction S Y)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan fibMap).1
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences fibMap hFib_weq)

/-- **Total-space summand equivalence from fiberwise slice equivalences (Sections 1 + 2 + `#4136`)**:
Combining the arrow-slice diagram (Section 1), the strict fiber comparisons (Section 2), and
`GerbeCohomologyClassification.hasSimplicialHomotopyInverse_of_kanFibration_over_trivialKanFibration`,
if for every vertex `b : Δ[0] ⟶ baseMappingAmbient S Y` the pullback along `fiberTargetEdgeOfVertex b`
satisfies the slice summand equivalence matching `Q_arr`, then the total-space restriction
`Z''.ι ≫ θ' : Z'' ⟶ Z` admits an actual simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_arrowSummand_of_sliceSummand [C.Quasicategory]
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (Q_arr : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)) → Prop)
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ baseMappingAmbient S Y,
      ∃ (Ph' : SlicePullback (SSet.const S) (SSet.const Y)
          (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
        (Q_slice : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
          HomotopyCategory.mk (Ph'.functor.app (op ⦋0⦌) g_slice)) → Prop),
        (∀ φ, Q_slice φ ↔ Q_arr (postcompCartSquare α g_slice b Ph' φ)) ∧
        HasSimplicialHomotopyInverse
          (summandPrecompositionMap α (SSet.const (Ph'.functor.app (op ⦋0⦌) g_slice))
            (@compositionSummandOfHomPred _ (quasicategory_simplicialOvercategory _)
              α (Ph'.functor.app (op ⦋0⦌) g_slice) Q_slice))) :
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let Z'' := componentSubcomplex (compositionSummandOfHomPred (sectionArrow α) g Q_arr)
    HasSimplicialHomotopyInverse (Z''.ι ≫ arrowPrecompositionMap α g) := by
  intro g Z''
  let hg₁ : (arrowEndpoint C 1).app (op ⦋0⦌) g = Y :=
    overcategoryArrow_app_arrowEndpoint_one Y g_slice
  let : (baseMappingAmbient S Y).KanComplex := kanComplex_baseMappingAmbient S Y
  let : (baseMappingTarget S Y).KanComplex := kanComplex_baseMappingTarget S Y
  let : Fibration (arrowTargetEvalAmbient α g hg₁) := fibration_arrowTargetEvalAmbient α g hg₁
  let : Fibration (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁) :=
    fibration_componentSummand (arrowTargetEvalAmbient α g hg₁) Z''
      (isComponentSummand_componentSubcomplex _)
  let : Fibration (arrowTargetEvalBase α g hg₁) := fibration_arrowTargetEvalBase α g hg₁
  refine hasSimplicialHomotopyInverse_of_kanFibration_over_trivialKanFibration
    (Z''.ι ≫ arrowPrecompositionMap α g) (Z''.ι ≫ arrowTargetEvalAmbient α g hg₁)
    (arrowTargetEvalBase α g hg₁) (baseIdRestriction S Y)
    (by rw [Category.assoc, arrowPrecompositionMap_comp_arrowTargetEvalBase, ← Category.assoc])
    (trivialKanFibrations_baseIdRestriction S Y) fun b ↦ ?_
  obtain ⟨Ph', Q_slice, hmatch, hSlice⟩ := hfib b
  exact hasSimplicialHomotopyInverse_fiberSummand_of_sliceSummand α g_slice b Ph' Q_arr Q_slice
    hmatch hSlice

end VertexFiberComparison

end StrictFiberComparisons

end

end HigherToposTheory.BandedGerbeMappingEquivalence
