module

public import HigherToposTheory.Chapter6.EssentialImageClosure
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.InfinityToposConnectivity

import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SlicePullbacks
import HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Slice reduction and inductive assembly for HTT Proposition 6.3.6.6

This module establishes the slice reduction step in the proof of
[HTT Proposition 6.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=655)
(April 9, 2017, printed pp. 637–638):

1. Every point slice `C_{/u}` of a `ConnectivityAmbient` quasicategory `C` inherits
   `ConnectivityAmbient` (`ConnectivityAmbient.overcategory`).
2. For any fully faithful functor `F : Y ⟶ X` between quasicategories and vertex `v : Y`,
   the induced map on point slices `pointSliceMap F v : Y_{/v} ⟶ X_{/F(v)}` inherits full
   faithfulness, left exactness (when `Y` has finite limits), preservation of simplicial
   colimits, and essential surjectivity on `m`-truncated objects whenever `F(v)` is
   `m`-truncated and `F` is essentially surjective on `m`-truncated objects.
3. Combining the slice reduction with `SimplicialMap.IsFullyFaithful.mem_essImage_of_gerbe_pullback`
   reduces HTT Proposition 6.3.6.6 to two internal ∞-topos inputs:
   - existence of `(n - 1)`-truncation with `n`-connective unit (`n ≥ 2`), and
   - gerbe delooping for `n`-connective `n`-truncated objects in point slices `X_{/u}`
     (`u` `(n - 1)`-truncated, `n ≥ 2`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint opEdgeMap opEdgeMap_comp
  HasSimplicialHomotopyInverse exists_edge_of_homotopyCategory_hom
  simplicialJoinStdIso suffixPointJoinBoundaryIso)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: `ConnectivityAmbient` passes to point slices -/

section ConnectivityAmbientOvercategory

variable {C : SSet.{u}}

/-- The right cone of a finite simplicial set is finite. -/
private theorem finite_rightCone (X : SSet.{u}) [X.Finite] :
    (simplicialJoin X (Δ[0] : SSet.{u})).Finite where
  finite := Finite.of_injective _
    (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding X
      (Δ[0] : SSet.{u})).injective

/-- Postcomposition commutes with both arrow endpoint evaluations `0` and `1`. -/
private theorem arrowEndpoint_comp_map {X Y : SSet.{u}} (f : X ⟶ Y) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ arrowEndpoint Y i = arrowEndpoint X i ≫ f := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc, ← Category.assoc]
  have hEq (Z : SSet.{u}) (g : Δ[n.unop.len] ⟶ (ihom (Δ[1] : SSet.{u})).obj Z) :
      g ≫ arrowEndpoint Z i =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint i Δ[n.unop.len] ≫ uncurry g := by
    rw [← curry_uncurry g, LeanFormalizations.Quasicategories.curry_arrowEndpoint, uncurry_curry]
  rw [hEq Y, hEq X, uncurry_natural_right, Category.assoc]

/-- A right fibration between quasicategories preserves and reflects pullback (`Λ[2, 2]`) limits. -/
private theorem IsRightFibration.isLimitDiagram_iff_comp_horn22
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ Y} (hp : IsRightFibration p)
    (q : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ p) := by
  let e : simplicialJoin (∂Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) :=
    suffixPointJoinBoundaryIso 0
  calc
    IsLimitDiagram q ↔
        IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) :=
      isLimitDiagram_iff_of_iso e q
    _ ↔ IsLimitDiagram
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ q) ≫ p) :=
      hp.isLimitDiagram_iff_comp_rightCone _
    _ ↔ IsLimitDiagram (q ≫ p) := by
      rw [Category.assoc]
      exact (isLimitDiagram_iff_of_iso e (q ≫ p)).symm

/-- A coCartesian edge of `arrowEndpoint C 1 : Fun(Δ¹, C) ⟶ C` has an equivalence as its
source (`arrowEndpoint C 0`) edge. -/
private theorem isIso_arrowEndpoint_zero_of_isCocartesianEdge
    [C.Quasicategory] (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hF : IsCocartesianEdge (arrowEndpoint C 1) F) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (F ≫ arrowEndpoint C 0)))) := by
  let : C.op.Quasicategory := quasicategory_op
  let k := lift (arrowEndpoint C 1) (arrowEndpoint C 0)
  have h := ((isBifibration_iff_bifibrationOp k).1
    (isBifibration_arrowEndpoint C)).isCartesianEdge_snd_iff (opEdgeMap F)
  have ht : bifibrationOp k ≫ snd C.op C.op = opFunctor.map (arrowEndpoint C 1) := by
    rw [bifibrationOp_snd]
    exact congrArg opFunctor.map (CartesianMonoidalCategory.lift_fst _ _)
  have hs : bifibrationOp k ≫ fst C.op C.op = opFunctor.map (arrowEndpoint C 0) := by
    rw [bifibrationOp_fst]
    exact congrArg opFunctor.map (CartesianMonoidalCategory.lift_snd _ _)
  have hCart : IsCartesianEdge (bifibrationOp k ≫ snd C.op C.op) (opEdgeMap F) := by
    rw [ht]
    exact hF
  have hIsoOp : IsIso (homMk (Edge.mk'
      (SSet.yonedaEquiv (opEdgeMap F ≫ opFunctor.map (arrowEndpoint C 0))))) := by
    rw [← hs]
    exact h.1 hCart
  have hComp : opEdgeMap F ≫ opFunctor.map (arrowEndpoint C 0) =
      opEdgeMap (F ≫ arrowEndpoint C 0) := (opEdgeMap_comp F (arrowEndpoint C 0)).symm
  rw [hComp] at hIsoOp
  let e := Edge.mk' (SSet.yonedaEquiv (F ≫ arrowEndpoint C 0))
  have hEdgeEq : (opEdge e).edge =
      (Edge.mk' (SSet.yonedaEquiv (opEdgeMap (F ≫ arrowEndpoint C 0)))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_opEdge e]
    change opEdgeMap (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (F ≫ arrowEndpoint C 0))) =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (opEdgeMap (F ≫ arrowEndpoint C 0)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hIsoOfEq {D : SSet.{u}} {a₁ a₂ b₁ b₂ : D _⦋0⦌} {m₁ : Edge a₁ b₁} {m₂ : Edge a₂ b₂}
      (hm : m₁.edge = m₂.edge) (h : IsIso (homMk m₂)) : IsIso (homMk m₁) := by
    obtain rfl : a₁ = a₂ := m₁.src_eq.symm.trans ((congrArg _ hm).trans m₂.src_eq)
    obtain rfl : b₁ = b₂ := m₁.tgt_eq.symm.trans ((congrArg _ hm).trans m₂.tgt_eq)
    exact Edge.ext hm ▸ h
  exact (isIso_homMk_opEdge_iff e).1 (hIsoOfEq hEdgeEq hIsoOp)

/-- Construct a `SSet.Homotopy` from a cylinder `K : A ⊗ Δ[1] ⟶ B`. -/
private def homotopyOfCylinder {A B : SSet.{u}} {f g : A ⟶ B}
    (K : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (h₀ : SSet.ι₀ ≫ K = f) (h₁ : SSet.ι₁ ≫ K = g) :
    SSet.Homotopy f g where
  h := K
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext
    rintro ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- Naturality of the source-projection homotopy induced by an associated left functor of a
slice pullback correspondence, together with `0`-truncation preservation by the pullback functor. -/
private theorem exists_sliceAdjunction_over_final
    [C.Quasicategory] (hCartC : IsCartesianFibration (arrowEndpoint C 1))
    {u t : C _⦋0⦌} (e : Edge u t) :
    ∃ (f : simplicialOvercategory (SSet.const u : (Δ[0] : SSet.{u}) ⟶ C) ⟶
          simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C))
      (g : simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) ⟶
          simplicialOvercategory (SSet.const u : (Δ[0] : SSet.{u}) ⟶ C)),
      IsQuasicategoryLeftAdjoint f g ∧
      Nonempty (mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const u)) ≅
        mapHomotopyCategory f ⋙
          mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const t))) ∧
      (∀ x : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
        IsTruncatedObject 0 x → IsTruncatedObject 0 (g.app (op ⦋0⦌) x)) := by
  have key {p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ C} {e' : (Δ[1] : SSet.{u}) ⟶ C}
      (h₀ : p₀ = edgeEndpointPoint e' 0) (h₁ : p₁ = edgeEndpointPoint e' 1) :
      ∃ (f : simplicialOvercategory p₀ ⟶ simplicialOvercategory p₁)
        (g : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀),
        IsQuasicategoryLeftAdjoint f g ∧
        Nonempty (mapHomotopyCategory (simplicialOvercategoryProjection p₀) ≅
          mapHomotopyCategory f ⋙
            mapHomotopyCategory (simplicialOvercategoryProjection p₁)) ∧
        (∀ x : (simplicialOvercategory p₁) _⦋0⦌,
          IsTruncatedObject 0 x → IsTruncatedObject 0 (g.app (op ⦋0⦌) x)) := by
    subst h₀ h₁
    let M := slicePullbackCorrespondence e'
    let D₀ := simplicialOvercategory (edgeEndpointPoint e' 0)
    let D₁ := simplicialOvercategory (edgeEndpointPoint e' 1)
    let : D₀.Quasicategory := quasicategory_simplicialOvercategory _
    let : D₁.Quasicategory := quasicategory_simplicialOvercategory _
    have pb := IsPullback.of_hasPullback (arrowEndpoint C 1) e'
    have hcart : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback pb hCartC
    have hcocart : IsCocartesianFibration M.projection :=
      (hCartC.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback).1
        (isCocartesianFibration_arrowEndpoint_one C) e'
    obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hCartC e'
    obtain ⟨f, hf⟩ := M.exists_isAssociatedLeft hcocart
    have hAdj : IsQuasicategoryLeftAdjoint f g :=
      ⟨⟨M, inferInstance, inferInstance, hcart, hcocart⟩, hf, hg⟩
    -- Build the natural isomorphism `mapHomotopyCategory π₀ ≅ mapHomotopyCategory f ⋙ mapHomotopyCategory π₁`.
    obtain ⟨F, hF⟩ := hf
    let Fhom : D₀ ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint C 1) e' := F.hom
    have harrow (i : Fin 2) :
        (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e' i) ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e' i).inv ≫
            pullback.fst _ _) ≫ pullback.fst _ _ = overcategoryArrow (edgeEndpointPoint e' i) := by
      simp only [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc]
    let K : D₀ ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
      Fhom ≫ pullback.fst (arrowEndpoint C 1) e' ≫ arrowEndpoint C 0
    have hK₀ : SSet.ι₀ ≫ K = simplicialOvercategoryProjection (edgeEndpointPoint e' 0) := by
      change (IntervalCorrespondence.intervalFace D₀ 0 ≫ F.hom) ≫
        pullback.fst (arrowEndpoint C 1) e' ≫ arrowEndpoint C 0 = _
      rw [F.atSource]
      change ((overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e' 0) ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e' 0).inv ≫
          pullback.fst _ _) ≫ pullback.fst _ _) ≫ arrowEndpoint C 0 = _
      rw [harrow 0, overcategoryArrow_source]
    have hK₁ : SSet.ι₁ ≫ K = f ≫ simplicialOvercategoryProjection (edgeEndpointPoint e' 1) := by
      change (IntervalCorrespondence.intervalFace D₀ 1 ≫ F.hom) ≫
        pullback.fst (arrowEndpoint C 1) e' ≫ arrowEndpoint C 0 = _
      rw [F.atTarget, Category.assoc]
      change f ≫ ((overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e' 1) ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e' 1).inv ≫
          pullback.fst _ _) ≫ pullback.fst _ _) ≫ arrowEndpoint C 0 = _
      rw [harrow 1, overcategoryArrow_source]
    let H : SSet.Homotopy (simplicialOvercategoryProjection (edgeEndpointPoint e' 0))
        (f ≫ simplicialOvercategoryProjection (edgeEndpointPoint e' 1)) :=
      homotopyOfCylinder K hK₀ hK₁
    have hHIso : ∀ x : D₀ _⦋0⦌,
        IsIso (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x)) := by
      intro x
      let edgeM : (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint C 1) e' :=
        IntervalCorrespondence.intervalEdge x ≫ Fhom
      have hCocartM : IsCocartesianEdge (pullback.snd (arrowEndpoint C 1) e') edgeM := hF x
      have hCocartEdge : IsCocartesianEdge (arrowEndpoint C 1)
          (edgeM ≫ pullback.fst (arrowEndpoint C 1) e') := by
        have hOpPb := SSet.opEquivalence.{u}.functor.map_isPullback pb
        have hOpEdge : opEdgeMap (edgeM ≫ pullback.fst (arrowEndpoint C 1) e') =
            opEdgeMap edgeM ≫ opFunctor.map (pullback.fst (arrowEndpoint C 1) e') :=
          opEdgeMap_comp edgeM (pullback.fst (arrowEndpoint C 1) e')
        have hOpCart : IsCartesianFibration (opFunctor.map (arrowEndpoint C 1)) :=
          isCocartesianFibration_arrowEndpoint_one C
        change IsCartesianEdge (opFunctor.map (arrowEndpoint C 1))
          (opEdgeMap (edgeM ≫ pullback.fst (arrowEndpoint C 1) e'))
        rw [hOpEdge]
        exact (hOpCart.isCartesianEdge_iff_of_isPullback hOpPb (opEdgeMap edgeM)).1 hCocartM
      have hIso := isIso_arrowEndpoint_zero_of_isCocartesianEdge _ hCocartEdge
      let e₁ := Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x
      let e₂ := Edge.mk' (SSet.yonedaEquiv
        ((edgeM ≫ pullback.fst (arrowEndpoint C 1) e') ≫ arrowEndpoint C 0))
      have hEdgeEq : e₁.edge = e₂.edge := by
        apply SSet.yonedaEquiv.symm.injective
        have h1 : SSet.yonedaEquiv.symm e₁.edge = IntervalCorrespondence.intervalEdge x ≫ K :=
          simplicialHomotopy_component_yoneda H x
        have h2 : SSet.yonedaEquiv.symm e₂.edge = IntervalCorrespondence.intervalEdge x ≫ K := by
          change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
          rw [Equiv.symm_apply_apply]
          simp only [edgeM, K, Category.assoc]
        exact h1.trans h2.symm
      have hIsoOfEq {a₁ a₂ b₁ b₂ : C _⦋0⦌} {m₁ : Edge a₁ b₁} {m₂ : Edge a₂ b₂}
          (hm : m₁.edge = m₂.edge) (h : IsIso (homMk m₂)) : IsIso (homMk m₁) := by
        obtain rfl : a₁ = a₂ := m₁.src_eq.symm.trans ((congrArg _ hm).trans m₂.src_eq)
        obtain rfl : b₁ = b₂ := m₁.tgt_eq.symm.trans ((congrArg _ hm).trans m₂.tgt_eq)
        exact Edge.ext hm ▸ h
      exact hIsoOfEq hEdgeEq hIso
    have hNatIso : Nonempty (mapHomotopyCategory (simplicialOvercategoryProjection (edgeEndpointPoint e' 0)) ≅
        mapHomotopyCategory f ⋙
          mapHomotopyCategory (simplicialOvercategoryProjection (edgeEndpointPoint e' 1))) := by
      let α := homotopyNatIsoOfHomotopy H hHIso
      have hComp : mapHomotopyCategory (f ≫ simplicialOvercategoryProjection (edgeEndpointPoint e' 1)) =
          mapHomotopyCategory f ⋙
            mapHomotopyCategory (simplicialOvercategoryProjection (edgeEndpointPoint e' 1)) := by
        change (hoFunctor.map (f ≫ simplicialOvercategoryProjection (edgeEndpointPoint e' 1))).toFunctor =
          (hoFunctor.map f ≫ hoFunctor.map (simplicialOvercategoryProjection (edgeEndpointPoint e' 1))).toFunctor
        rw [Functor.map_comp]
      exact ⟨α ≪≫ eqToIso hComp⟩
    -- Preservation of `0`-truncated objects by `g` via pullback stability of `0`-truncated morphisms.
    have hgTrunc : ∀ x : D₁ _⦋0⦌, IsTruncatedObject 0 x → IsTruncatedObject 0 (g.app (op ⦋0⦌) x) := by
      intro x hx
      obtain ⟨G, hG⟩ := hg
      let Ghom : D₁ ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint C 1) e' := G.hom
      let edgeG : (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint C 1) e' :=
        IntervalCorrespondence.intervalEdge x ≫ Ghom
      let sqEdge : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
        edgeG ≫ pullback.fst (arrowEndpoint C 1) e'
      have hSqCart : IsCartesianEdge (arrowEndpoint C 1) sqEdge :=
        (hCartC.isCartesianEdge_iff_of_isPullback pb edgeG).1 (hG x)
      have hSqLim : IsLimitDiagram (arrowCoherentSquare sqEdge) :=
        (isCartesianEdge_arrowTarget_iff_isLimitDiagram sqEdge).1 hSqCart
      have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x =
          SSet.const x ≫ IntervalCorrespondence.intervalFace D₁ 0 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace]
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
            stdSimplex.δ_one_eq_const]
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x =
          SSet.const x ≫ IntervalCorrespondence.intervalFace D₁ 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace]
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
            stdSimplex.δ_zero_eq_const]
      have hv0 : sqEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (overcategoryArrow (edgeEndpointPoint e' 0)).app (op ⦋0⦌) (g.app (op ⦋0⦌) x) := by
        apply SSet.yonedaEquiv.symm.injective
        rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← stdSimplex.δ_one_eq_const]
        have hAtSrc : IntervalCorrespondence.intervalFace D₁ 0 ≫ Ghom = g ≫ M.sourceInclusion :=
          G.atSource
        calc stdSimplex.δ (1 : Fin 2) ≫ sqEdge
            = ((stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x) ≫ Ghom) ≫
                pullback.fst (arrowEndpoint C 1) e' := by
              simp only [sqEdge, edgeG, Category.assoc]
          _ = (SSet.const x ≫ (IntervalCorrespondence.intervalFace D₁ 0 ≫ Ghom)) ≫
                pullback.fst (arrowEndpoint C 1) e' := by
              rw [hδ1]; simp only [Category.assoc]
          _ = SSet.const x ≫ g ≫
                ((overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e' 0) ≫
                  (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e' 0).inv ≫
                    pullback.fst _ _) ≫ pullback.fst _ _) := by
              rw [hAtSrc]
              change (SSet.const x ≫ g ≫ (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e' 0) ≫
                (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e' 0).inv ≫
                  pullback.fst _ _)) ≫ pullback.fst _ _ = _
              simp only [Category.assoc]
          _ = SSet.yonedaEquiv.symm ((overcategoryArrow (edgeEndpointPoint e' 0)).app (op ⦋0⦌)
                (g.app (op ⦋0⦌) x)) := by
              rw [harrow 0, ← Category.assoc, SSet.const_comp, SSet.const_comp,
                SSet.yonedaEquiv_symm_zero]
      have hv1 : sqEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (overcategoryArrow (edgeEndpointPoint e' 1)).app (op ⦋0⦌) x := by
        apply SSet.yonedaEquiv.symm.injective
        rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← stdSimplex.δ_zero_eq_const]
        have hAtTgt : IntervalCorrespondence.intervalFace D₁ 1 ≫ Ghom = M.targetInclusion :=
          G.atTarget
        calc stdSimplex.δ (0 : Fin 2) ≫ sqEdge
            = ((stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge x) ≫ Ghom) ≫
                pullback.fst (arrowEndpoint C 1) e' := by
              simp only [sqEdge, edgeG, Category.assoc]
          _ = (SSet.const x ≫ (IntervalCorrespondence.intervalFace D₁ 1 ≫ Ghom)) ≫
                pullback.fst (arrowEndpoint C 1) e' := by
              rw [hδ0]; simp only [Category.assoc]
          _ = SSet.const x ≫
                ((overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e' 1) ≫
                  (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e' 1).inv ≫
                    pullback.fst _ _) ≫ pullback.fst _ _) := by
              rw [hAtTgt]
              change (SSet.const x ≫ (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e' 1) ≫
                (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e' 1).inv ≫
                  pullback.fst _ _)) ≫ pullback.fst _ _ = _
              simp only [Category.assoc]
          _ = SSet.yonedaEquiv.symm ((overcategoryArrow (edgeEndpointPoint e' 1)).app (op ⦋0⦌) x) := by
              rw [harrow 1, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      have hEdge1 : (arrowVertexEdge (sqEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).edge =
          (overVertexEdgeStruct (e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) x).edge := by
        rw [hv1]
        exact arrowVertexEdge_overcategoryArrow x
      have hEdge0 : (arrowVertexEdge (sqEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge =
          (overVertexEdgeStruct (e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
            (g.app (op ⦋0⦌) x)).edge := by
        rw [hv0]
        exact arrowVertexEdge_overcategoryArrow (g.app (op ⦋0⦌) x)
      have hTrunc1 : IsTruncatedMorphism 0
          (overVertexEdgeStruct (e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) x) := by
        rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
          overcategoryVertex_overVertexEdgeStruct]
        exact hx
      have hTrunc1' : IsTruncatedMorphism 0
          (arrowVertexEdge (sqEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
        have hEq {a₁ a₂ b₁ b₂ : C _⦋0⦌} {m₁ : Edge a₁ b₁} {m₂ : Edge a₂ b₂}
            (hm : m₁.edge = m₂.edge) (h : IsTruncatedMorphism 0 m₂) : IsTruncatedMorphism 0 m₁ := by
          obtain rfl : a₁ = a₂ := m₁.src_eq.symm.trans ((congrArg _ hm).trans m₂.src_eq)
          obtain rfl : b₁ = b₂ := m₁.tgt_eq.symm.trans ((congrArg _ hm).trans m₂.tgt_eq)
          exact Edge.ext hm ▸ h
        exact hEq hEdge1 hTrunc1
      have hTrunc0' := hSqLim.isTruncatedMorphism_of_pullback hTrunc1'
      have hTrunc0 : IsTruncatedMorphism 0
          (overVertexEdgeStruct (e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
            (g.app (op ⦋0⦌) x)) := by
        have hEq {a₁ a₂ b₁ b₂ : C _⦋0⦌} {m₁ : Edge a₁ b₁} {m₂ : Edge a₂ b₂}
            (hm : m₁.edge = m₂.edge) (h : IsTruncatedMorphism 0 m₁) : IsTruncatedMorphism 0 m₂ := by
          obtain rfl : a₁ = a₂ := m₁.src_eq.symm.trans ((congrArg _ hm).trans m₂.src_eq)
          obtain rfl : b₁ = b₂ := m₁.tgt_eq.symm.trans ((congrArg _ hm).trans m₂.tgt_eq)
          exact Edge.ext hm ▸ h
        exact hEq hEdge0 hTrunc0'
      rw [← overcategoryVertex_overVertexEdgeStruct
        (e'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (g.app (op ⦋0⦌) x)]
      exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1 hTrunc0
    exact ⟨f, g, hAdj, hNatIso, hgTrunc⟩
  refine key (e' := SSet.yonedaEquiv.symm e.edge) ?_ ?_
  · rw [edgeEndpointPoint_zero, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [edgeEndpointPoint_one, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- **Connectivity ambient transfers to point slices.** If `C` satisfies `ConnectivityAmbient`,
then so does every point slice `C_{/u}`. -/
theorem ConnectivityAmbient.overcategory (hC : ConnectivityAmbient C) (u : C _⦋0⦌) :
    ConnectivityAmbient (simplicialOvercategory (SSet.const u : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let := hC.quasicategory
  let X := simplicialOvercategory (SSet.const u : (Δ[0] : SSet.{u}) ⟶ C)
  let : X.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const u : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  have hCartX : IsCartesianFibration (arrowEndpoint X 1) :=
    isCartesianFibration_arrowTarget_simplicialOvercategory hC.isCartesianFibration u
  have hColimX : ∀ p : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit p c := by
    intro p
    obtain ⟨c, hc, -⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp
      (SSet.const u : (Δ[0] : SSet.{u}) ⟶ C) p (hC.exists_isInfinityColimit (p ≫ π))
    exact ⟨c, hc⟩
  refine ⟨inferInstance, hCartX, ⟨overcategoryVertex (Edge.id u), isFinal_overcategoryVertex_id u⟩,
    ?_, hColimX, ?_, ?_⟩
  · -- Finite limits in `C_{/u}` from finite limits in `C`.
    intro K _ d
    have : (simplicialJoin K (Δ[0] : SSet.{u})).Finite := finite_rightCone K
    obtain ⟨r, hr, hlim⟩ := hC.exists_isLimitDiagram (simplicialJoin K (Δ[0] : SSet.{u}))
      (overcategoryJoinDiagram _ d)
    obtain ⟨q, hq, -, hqlim⟩ := exists_limitDiagram_overcategory _ d hr hlim
    exact ⟨q, hq, hqlim⟩
  · -- Universal simplicial colimits in `C_{/u}` via HTT Lemma 6.1.3.3 (5).
    rw [hasUniversalColimitsOfShape_iff_cartesianTransformation hCartX hColimX]
    intro α hα hColim1
    have hPresPb : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
        IsLimitDiagram c → IsLimitDiagram (c ≫ π) :=
      fun c hc ↦ (hπ.isLimitDiagram_iff_comp_horn22 c).1 hc
    have hαπ : IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{u})).map π) :=
      hα.postcomp_of_preservesPullbacks hPresPb
    have hEnd (i : Fin 2) :
        (α ≫ (ihom (Δ[1] : SSet.{u})).map π) ≫ arrowEndpoint C i = (α ≫ arrowEndpoint X i) ≫ π := by
      rw [Category.assoc, arrowEndpoint_comp_map π i, Category.assoc]
    have hColim1π : IsColimitDiagram ((α ≫ (ihom (Δ[1] : SSet.{u})).map π) ≫ arrowEndpoint C 1) := by
      have h1 : IsColimitDiagram ((α ≫ arrowEndpoint X 1) ≫ π) :=
        (isColimitDiagram_iff_isColimitDiagram_comp_projection _ (α ≫ arrowEndpoint X 1)
          (hC.exists_isInfinityColimit _)).1 hColim1
      exact (hEnd 1).symm ▸ h1
    have hColim0π : IsColimitDiagram ((α ≫ (ihom (Δ[1] : SSet.{u})).map π) ≫ arrowEndpoint C 0) :=
      (hasUniversalColimitsOfShape_iff_cartesianTransformation
        hC.isCartesianFibration hC.exists_isInfinityColimit).1
        hC.hasUniversalColimitsOfShape _ hαπ hColim1π
    have hColim0π' : IsColimitDiagram ((α ≫ arrowEndpoint X 0) ≫ π) := (hEnd 0) ▸ hColim0π
    exact isColimitDiagram_of_isColimitDiagram_comp_projection _ _ hColim0π'
  · -- Epimorphisms for `0`-truncated targets in `C_{/u}` are effective epimorphisms.
    intro a b f hInj
    rw [isEffectiveEpimorphism_iff_map_sliceProjection _ hC.exists_isInfinityColimit f]
    apply hC.isEffectiveEpimorphism_of_injective (f.map π)
    intro T₀ hT₀ φ ψ hEq
    obtain ⟨t, ht⟩ := hC.exists_isFinal
    obtain ⟨eRaw, heSrc, heTgt⟩ := ht.exists_hom u
    let e : Edge u t := Edge.mk eRaw heSrc heTgt
    obtain ⟨fAdj, gAdj, hAdj, ⟨α⟩, hgTrunc⟩ := exists_sliceAdjunction_over_final hC.isCartesianFibration e
    obtain ⟨adj⟩ := hAdj.nonempty_adjunction
    let Dt := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
    let : Dt.Quasicategory := quasicategory_simplicialOvercategory _
    let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
    have hπtTriv : trivialKanFibrations πt :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
    have hπtCatEq : SSet.categoricalEquivalences πt :=
      categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hπtTriv)
    let : (mapHomotopyCategory πt).IsEquivalence :=
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences πt).2
        hπtCatEq).isEquivalence_mapHomotopyCategory
    obtain ⟨eTRaw, hTSrc, hTTgt⟩ := ht.exists_hom T₀
    let eT : Edge T₀ t := Edge.mk eTRaw hTSrc hTTgt
    let x : Dt _⦋0⦌ := overcategoryVertex eT
    have hxπ : πt.app (op ⦋0⦌) x = T₀ := simplicialOvercategoryProjection_overcategoryVertex eT
    have hxTrunc : IsTruncatedObject 0 x :=
      (isTruncatedObject_iff_of_categoricalEquivalence hπtCatEq x).1 (hxπ.symm ▸ hT₀)
    have hTTrunc : IsTruncatedObject 0 (gAdj.app (op ⦋0⦌) x) := hgTrunc x hxTrunc
    -- Build the natural equivalence `Hom_{ho(X)}(w, gAdj x) ≃ Hom_{ho(C)}(π w, T₀)`.
    let eqX : (mapHomotopyCategory πt).obj (HomotopyCategory.mk x) ≅ HomotopyCategory.mk T₀ :=
      eqToIso (congrArg HomotopyCategory.mk hxπ)
    let ffπt := (mapHomotopyCategory πt).asEquivalence.fullyFaithfulFunctor
    let Φ (w : X.HomotopyCategory) :
        (w ⟶ HomotopyCategory.mk (gAdj.app (op ⦋0⦌) x)) ≃
          ((mapHomotopyCategory π).obj w ⟶ HomotopyCategory.mk T₀) :=
      (adj.homEquiv w (HomotopyCategory.mk x)).symm.trans
        (ffπt.homEquiv.trans (Iso.homCongr (α.app w).symm eqX))
    have hΦ_nat : ∀ {w₁ w₂ : X.HomotopyCategory} (k : w₁ ⟶ w₂)
        (m : w₂ ⟶ HomotopyCategory.mk (gAdj.app (op ⦋0⦌) x)),
        Φ w₁ (k ≫ m) = (mapHomotopyCategory π).map k ≫ Φ w₂ m := by
      intro w₁ w₂ k m
      let m' : w₂ ⟶ (mapHomotopyCategory gAdj).obj (HomotopyCategory.mk x) := m
      have hAdjNat : (adj.homEquiv w₁ (HomotopyCategory.mk x)).symm (k ≫ m') =
          (mapHomotopyCategory fAdj).map k ≫ (adj.homEquiv w₂ (HomotopyCategory.mk x)).symm m' :=
        adj.homEquiv_naturality_left_symm k m'
      change (α.app w₁).hom ≫ (mapHomotopyCategory πt).map
        ((adj.homEquiv w₁ (HomotopyCategory.mk x)).symm (k ≫ m')) ≫ eqX.hom =
        (mapHomotopyCategory π).map k ≫ (α.app w₂).hom ≫ (mapHomotopyCategory πt).map
          ((adj.homEquiv w₂ (HomotopyCategory.mk x)).symm m') ≫ eqX.hom
      rw [hAdjNat, Functor.map_comp]
      have hnat : (mapHomotopyCategory π).map k ≫ (α.app w₂).hom =
          (α.app w₁).hom ≫ (mapHomotopyCategory πt).map ((mapHomotopyCategory fAdj).map k) :=
        α.hom.naturality k
      rw [← Category.assoc ((mapHomotopyCategory π).map k), hnat, Category.assoc, Category.assoc]
    -- Transport `φ, ψ` back to `Hom_{ho(X)}(b, gAdj x)`.
    let φ' := (Φ (HomotopyCategory.mk b)).symm φ
    let ψ' := (Φ (HomotopyCategory.mk b)).symm ψ
    have hEq' : homMk f ≫ φ' = homMk f ≫ ψ' := by
      apply (Φ (HomotopyCategory.mk a)).injective
      rw [hΦ_nat, hΦ_nat]
      have hφ : Φ (HomotopyCategory.mk b) φ' = φ := (Φ (HomotopyCategory.mk b)).apply_symm_apply φ
      have hψ : Φ (HomotopyCategory.mk b) ψ' = ψ := (Φ (HomotopyCategory.mk b)).apply_symm_apply ψ
      rw [hφ, hψ, mapHomotopyCategory_map_homMk]
      exact hEq
    have hφψ' : φ' = ψ' := hInj (gAdj.app (op ⦋0⦌) x) hTTrunc hEq'
    exact (Φ (HomotopyCategory.mk b)).symm.injective hφψ'

end ConnectivityAmbientOvercategory

/-! ### Section 2: `pointSliceMap` preserves full faithfulness, exactness, and truncated ess. surj. -/

section PointSliceMapProperties

variable {X Y : SSet.{u}}

/-- A simplicial map between Kan complexes with a simplicial homotopy inverse is a categorical
equivalence. -/
private theorem isCategoricalEquivalence_of_hasSimplicialHomotopyInverse
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) :
    SimplicialMap.IsCategoricalEquivalence f := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).2 hf

set_option backward.isDefEq.respectTransparency false in
/-- **Full faithfulness passes to point slices.** If `F : Y ⟶ X` is fully faithful between
quasicategories and `v : Y _⦋0⦌`, then `pointSliceMap F v : Y_{/v} ⟶ X_{/F(v)}` is fully
faithful. -/
theorem SimplicialMap.IsFullyFaithful.isFullyFaithful_pointSliceMap
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    (v : Y _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (pointSliceMap F v) := by
  let pY : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const v
  let pX : (Δ[0] : SSet.{u}) ⟶ X := SSet.const (F.app (op ⦋0⦌) v)
  let πY := simplicialOvercategoryProjection pY
  let πX := simplicialOvercategoryProjection pX
  have hπYRight : IsRightFibration πY := isRightFibration_simplicialOvercategoryProjection pY
  have hπXRight : IsRightFibration πX := isRightFibration_simplicialOvercategoryProjection pX
  have hπXInner : InnerFibration πX :=
    (IsRightFibration.isCartesianFibration hπXRight).innerFibration
  -- Factor `pointSliceMap F v` through `P := pullback πX F`.
  let φ : simplicialOvercategory pY ⟶ pullback πX F :=
    pullback.lift (pointSliceMap F v) πY (pointSliceMap_projection F v)
  have hFac : φ ≫ pullback.fst πX F = pointSliceMap F v := pullback.lift_fst _ _ _
  have hOver : φ ≫ pullback.snd πX F = πY := pullback.lift_snd _ _ _
  have hPstFF : SimplicialMap.IsFullyFaithful (pullback.fst πX F) :=
    isFullyFaithful_pullback_fst_of_innerFibration πX F hF
  -- Show `φ` is a categorical equivalence via fiberwise equivalence of right fibrations over `Y`.
  have hqRight : IsRightFibration (pullback.snd πX F) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
        (IsPullback.of_hasPullback πX F)
        ((isRightFibration_iff_rightFibrations πX).1 hπXRight))
  have hqCart := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hqRight
  have hpCart : IsCartesianFibration (φ ≫ pullback.snd πX F) := by
    rw [hOver]
    exact IsRightFibration.isCartesianFibration hπYRight
  have hφCatEq : SimplicialMap.IsCategoricalEquivalence φ := by
    refine categoricalEquivalence_of_cartesianFibration_vertexFibers φ (pullback.snd πX F)
      hpCart hqCart.1 (fun e _ ↦ hqCart.2 _) (fun a ↦ ?_)
    -- Compare the strict fiber over `a` with `sharedRightMappingSpaceMap F a v`.
    let ptA : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const a
    let ptFA : (Δ[0] : SSet.{u}) ⟶ X := SSet.const (F.app (op ⦋0⦌) a)
    have hpt : ptA ≫ F = ptFA := SSet.const_comp a F
    let fFib := baseChangeMap (r := φ) (q := pullback.snd πX F) (p := φ ≫ pullback.snd πX F) rfl ptA
    -- Domain isomorphism: `pullback (φ ≫ pullback.snd πX F) ptA ≅ sharedRightMappingSpace a v`.
    have hpbDom : IsPullback
        (pullback.fst (φ ≫ pullback.snd πX F) ptA ≫ (simplicialOvercategoryIsoShared pY).hom)
        (pullback.snd (φ ≫ pullback.snd πX F) ptA)
        (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection pY) ptA := by
      have h1 : IsPullback (pullback.fst (φ ≫ pullback.snd πX F) ptA)
          (pullback.snd (φ ≫ pullback.snd πX F) ptA) πY ptA := by
        rw [← hOver]
        exact IsPullback.of_hasPullback (φ ≫ pullback.snd πX F) ptA
      refine h1.of_iso (Iso.refl _) (simplicialOvercategoryIsoShared pY) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) ?_ (by simp)
      simp only [Iso.refl_hom, Category.comp_id]
      exact (simplicialOvercategoryIsoShared_projection pY).symm
    let eDom : pullback (φ ≫ pullback.snd πX F) ptA ≅
        LeanFormalizations.Quasicategories.rightMappingSpace a v := hpbDom.isoPullback
    -- Codomain isomorphism: `pullback (pullback.snd πX F) ptA ≅ sharedRightMappingSpace (F a) (F v)`.
    have hpbCod : IsPullback
        ((pullback.fst (pullback.snd πX F) ptA ≫ pullback.fst πX F) ≫
          (simplicialOvercategoryIsoShared pX).hom)
        (pullback.snd (pullback.snd πX F) ptA)
        (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection pX) ptFA := by
      have h1 : IsPullback
          (pullback.fst (pullback.snd πX F) ptA ≫ pullback.fst πX F)
          (pullback.snd (pullback.snd πX F) ptA) πX ptFA := by
        rw [← hpt]
        exact (IsPullback.of_hasPullback (pullback.snd πX F) ptA).paste_horiz
          (IsPullback.of_hasPullback πX F)
      refine h1.of_iso (Iso.refl _) (simplicialOvercategoryIsoShared pX) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) ?_ (by simp)
      simp only [Iso.refl_hom, Category.comp_id]
      exact (simplicialOvercategoryIsoShared_projection pX).symm
    let eCod : pullback (pullback.snd πX F) ptA ≅
        LeanFormalizations.Quasicategories.rightMappingSpace (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) v) :=
      hpbCod.isoPullback
    -- Show `fFib ≫ eCod.hom = eDom.hom ≫ sharedRightMappingSpaceMap F a v`.
    have hSq : fFib ≫ eCod.hom = eDom.hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap F a v := by
      let T := pullback (φ ≫ pullback.snd πX F) ptA
      apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T
        (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) v)).injective
      apply Subtype.ext
      rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv]
      -- Identify both sides via `simplicialOvercategoryIsoShared_homEquiv`.
      have hLeft : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T
          (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) v) (fFib ≫ eCod.hom)).val =
          (simplicialOvercategoryHomEquiv pX T (pullback.fst (φ ≫ pullback.snd πX F) ptA ≫
            pointSliceMap F v)).val := by
        have hFst : (fFib ≫ eCod.hom) ≫
            pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection pX) ptFA =
            (pullback.fst (φ ≫ pullback.snd πX F) ptA ≫ pointSliceMap F v) ≫
              (simplicialOvercategoryIsoShared pX).hom := by
          rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← Category.assoc, ← Category.assoc,
            baseChangeMap_fst, Category.assoc, Category.assoc, ← Category.assoc φ, hFac,
            ← Category.assoc]
        change (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction Δ[0]).homEquiv T
          (Under.mk pX)).symm ((fFib ≫ eCod.hom) ≫
            pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection pX) ptFA)).right = _
        rw [hFst]
        exact simplicialOvercategoryIsoShared_homEquiv pX _
      have hRight : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T a v eDom.hom).val =
          (simplicialOvercategoryHomEquiv pY T (pullback.fst (φ ≫ pullback.snd πX F) ptA)).val := by
        have hFst : eDom.hom ≫
            pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection pY) ptA =
            pullback.fst (φ ≫ pullback.snd πX F) ptA ≫
              (simplicialOvercategoryIsoShared pY).hom :=
          IsPullback.isoPullback_hom_fst hpbDom
        change (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction Δ[0]).homEquiv T
          (Under.mk pY)).symm (eDom.hom ≫
            pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection pY) ptA)).right = _
        rw [hFst]
        exact simplicialOvercategoryIsoShared_homEquiv pY _
      rw [hLeft, hRight, pointSliceMap, simplicialOvercategoryHomEquiv_change, ← prod_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hMapHE : HasSimplicialHomotopyInverse
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap F a v) :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).1
        hF a v
    let : (LeanFormalizations.Quasicategories.rightMappingSpace a v).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a v
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (F.app (op ⦋0⦌) a)
        (F.app (op ⦋0⦌) v)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have hMapCatEq : SimplicialMap.IsCategoricalEquivalence
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap F a v) :=
      isCategoricalEquivalence_of_hasSimplicialHomotopyInverse hMapHE
    have hEq : fFib = eDom.hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap F a v ≫ eCod.inv := by
      rw [← Category.assoc, ← hSq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change SimplicialMap.IsCategoricalEquivalence fFib
    rw [hEq]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso eDom.hom).comp
      (hMapCatEq.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso eCod.inv))
  rw [← hFac]
  have hφFF : SimplicialMap.IsFullyFaithful φ :=
    ((SimplicialMap.isGeometricEquivalence_iff φ).1 hφCatEq).1
  exact SimplicialMap.IsFullyFaithful.comp hφFF hPstFF

/-- **Left exactness passes to point slices.** If `Y` admits finite limits and `F : Y ⟶ X` is left
exact, then `pointSliceMap F v : Y_{/v} ⟶ X_{/F(v)}` is left exact. -/
theorem IsLeftExact.isLeftExact_pointSliceMap
    [Y.Quasicategory] [X.Quasicategory]
    (hYLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
        simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = d ∧ IsLimitDiagram q)
    {F : Y ⟶ X} (hLex : IsLeftExact F) (v : Y _⦋0⦌) :
    IsLeftExact (pointSliceMap F v) := by
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hSliceFinLim : AdmitsFiniteColimits
      (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y)).op := by
    rw [admitsFiniteColimits_op_iff_exists_isInfinityLimit]
    intro K _ d
    have : (simplicialJoin K (Δ[0] : SSet.{u})).Finite := finite_rightCone K
    obtain ⟨r, hr, hlim⟩ := hYLim (simplicialJoin K (Δ[0] : SSet.{u}))
      (overcategoryJoinDiagram _ d)
    obtain ⟨q, hq, -, hqlim⟩ := exists_limitDiagram_overcategory _ d hr hlim
    refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hqlim
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hSliceFinLim]
  intro K _ q hq
  exact isLimitDiagram_comp_pointSliceMap F v hq fun r hr ↦
    hLex.isLimitDiagram_postcomp (finite_rightCone K) hr

/-- **Preservation of simplicial colimits passes to point slices.** -/
theorem pointSliceMap_preserves_simplicialColimits
    [Y.Quasicategory] [X.Quasicategory]
    (hYColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ Y, ∃ c, IsInfinityColimit p c)
    (F : Y ⟶ X)
    (hPresColim : ∀ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    (v : Y _⦋0⦌)
    (c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y))
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ pointSliceMap F v) := by
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hcBase : IsColimitDiagram (c ≫ simplicialOvercategoryProjection _) :=
    (isColimitDiagram_iff_isColimitDiagram_comp_projection _ c (hYColim _)).1 hc
  have hFcBase : IsColimitDiagram ((c ≫ pointSliceMap F v) ≫ simplicialOvercategoryProjection _) := by
    rw [Category.assoc, pointSliceMap_projection, ← Category.assoc]
    exact hPresColim _ hcBase
  exact isColimitDiagram_of_isColimitDiagram_comp_projection _ _ hFcBase

/-- Explicit formula for `sourceHom` on an edge in a point slice. -/
private theorem sourceHom_homMk {C : SSet.{u}} [C.Quasicategory] {a b x : C _⦋0⦌}
    {f : Edge a x} {g : Edge b x} (k : Edge (overcategoryVertex f) (overcategoryVertex g)) :
    sourceHom (f := f) (g := g) (homMk k) =
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex f).symm) ≫
        homMk (k.map (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex g)) := by
  have hInv : ∀ {o₁ o₂ : Over (HomotopyCategory.mk x)} (h : o₁ = o₂),
      (eqToIso h).inv.left = eqToHom (congrArg (fun o : Over (HomotopyCategory.mk x) ↦ o.left) h.symm) := by
    rintro _ _ rfl; rfl
  have hHom : ∀ {o₁ o₂ : Over (HomotopyCategory.mk x)} (h : o₁ = o₂),
      (eqToIso h).hom.left = eqToHom (congrArg (fun o : Over (HomotopyCategory.mk x) ↦ o.left) h) := by
    rintro _ _ rfl; rfl
  simp only [sourceHom, overIso, Over.comp_left, overHomotopyFunctor_map_homMk, hInv, hHom]
  rfl

/-- **Essential surjectivity on `m`-truncated objects passes to point slices over `m`-truncated
images.** -/
theorem SimplicialMap.IsFullyFaithful.essSurj_truncated_pointSliceMap
    [Y.Quasicategory] [X.Quasicategory] {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    {m : ℤ}
    (hEss : ∀ y : X _⦋0⦌, IsTruncatedObject m y →
      (mapHomotopyCategory F).essImage (HomotopyCategory.mk y))
    {v : Y _⦋0⦌} (hFv : IsTruncatedObject m (F.app (op ⦋0⦌) v))
    (a : (simplicialOvercategory
      (SSet.const (F.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌)
    (ha : IsTruncatedObject m a) :
    (mapHomotopyCategory (pointSliceMap F v)).essImage (HomotopyCategory.mk a) := by
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let g := overVertexEdgeStruct (F.app (op ⦋0⦌) v) a
  have haEq : overcategoryVertex g = a := overcategoryVertex_overVertexEdgeStruct _ a
  have hgTrunc : IsTruncatedMorphism m g :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory m g).2 (haEq.symm ▸ ha)
  have haSrcTrunc : IsTruncatedObject m
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) a) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism hFv g).2 hgTrunc
  obtain ⟨bObj, ⟨iso⟩⟩ := hEss _ haSrcTrunc
  induction bObj using HomotopyCategory.rec with
  | mk b =>
    change HomotopyCategory.mk (F.app (op ⦋0⦌) b) ≅
      HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌) a) at iso
    obtain ⟨hFFOrd⟩ := hF.ordinary
    let : (mapHomotopyCategory F).Full := hFFOrd.full
    let hMap : (mapHomotopyCategory F).obj (HomotopyCategory.mk b) ⟶
        (mapHomotopyCategory F).obj (HomotopyCategory.mk v) :=
      iso.hom ≫ homMk g
    obtain ⟨eHom, heHom⟩ := (mapHomotopyCategory F).map_surjective hMap
    obtain ⟨e, heEdge⟩ := exists_edge_of_homotopyCategory_hom eHom
    change Edge b v at e
    change homMk e = eHom at heEdge
    have heHom' : iso.hom ≫ homMk g = homMk (e.map F) := by
      have h1 : (mapHomotopyCategory F).map (homMk e) = hMap := by
        rw [heEdge]; exact heHom
      rw [mapHomotopyCategory_map_homMk] at h1
      exact h1.symm
    obtain ⟨k, hk⟩ := exists_sourceHom_eq (f := e.map F) (g := g) iso.hom heHom'
    obtain ⟨kEdge, hkEdge⟩ := exists_edge_of_homotopyCategory_hom k
    change Edge (overcategoryVertex (e.map F)) (overcategoryVertex g) at kEdge
    change homMk kEdge = k at hkEdge
    have hk' : sourceHom (f := e.map F) (g := g) (homMk kEdge) = iso.hom := by
      rw [hkEdge]; exact hk
    have hkIsoBase : IsIso (homMk (kEdge.map (simplicialOvercategoryProjection _))) := by
      rw [sourceHom_homMk] at hk'
      have hComp : IsIso (homMk (kEdge.map (simplicialOvercategoryProjection _)) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex g))) := by
        have h1 : IsIso (eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex (e.map F)).symm) ≫
          (homMk (kEdge.map (simplicialOvercategoryProjection _)) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex g)))) := by
          rw [hk']; infer_instance
        exact IsIso.of_isIso_comp_left
          (eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex (e.map F)).symm))
          (homMk (kEdge.map (simplicialOvercategoryProjection _)) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (simplicialOvercategoryProjection_overcategoryVertex g)))
      exact IsIso.of_isIso_comp_right
        (homMk (kEdge.map (simplicialOvercategoryProjection _)))
        (eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex g)))
    have hkIso : IsIso (homMk kEdge) :=
      isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _)
        kEdge hkIsoBase
    refine ⟨HomotopyCategory.mk (overcategoryVertex e), ⟨?_⟩⟩
    change HomotopyCategory.mk ((pointSliceMap F v).app (op ⦋0⦌) (overcategoryVertex e)) ≅
      HomotopyCategory.mk a
    rw [pointSliceMap_overcategoryVertex]
    exact asIso (homMk kEdge) ≪≫ eqToIso (congrArg HomotopyCategory.mk haEq)

end PointSliceMapProperties

/-! ### Section 3: Inductive assembly reducing HTT Proposition 6.3.6.6 to truncations and delooping -/

section InductiveAssembly

variable {X Y : SSet.{u}}

/-- **Postcomposition with an equivalence preserves `n`-connectivity.** -/
private theorem isNConnective_of_postcomp_iso [X.Quasicategory]
    {x u v : X _⦋0⦌} {η : Edge x u} {e : Edge x v} {i : HomotopyCategory.mk v ≅ HomotopyCategory.mk u}
    (h : homMk η ≫ i.inv = homMk e) {n : WithBot (WithTop ℕ)} (hη : IsNConnective n η) :
    IsNConnective n e := by
  have hSq : AreHomotopic (SSet.yonedaEquiv.symm η.edge) (SSet.yonedaEquiv.symm e.edge) := by
    refine areHomotopic_of_commSq (Iso.refl _) i.symm ?_
    simpa only [Iso.refl_hom, Category.id_comp, Iso.symm_hom] using h
  exact (isNConnective_iff_of_areHomotopic hSq n).1 hη

/-- **Inductive step for HTT Proposition 6.3.6.6.** Suppose `F : Y ⟶ X` is fully faithful, left
exact, preserves simplicial colimits, and is essentially surjective on `(n - 1)`-truncated objects
(`n ≥ 2`). If `X` admits `(n - 1)`-truncations with `n`-connective units and every `n`-connective
`n`-truncated object in a slice `X_{/u}` (`u` `(n - 1)`-truncated) admits a gerbe delooping
pullback square, then `F` is essentially surjective on `n`-truncated objects. -/
theorem SimplicialMap.IsFullyFaithful.essSurj_truncated_step
    [Y.Quasicategory] (hX : ConnectivityAmbient X) {F : Y ⟶ X} (hF : SimplicialMap.IsFullyFaithful F)
    (hYLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Y,
        simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = d ∧ IsLimitDiagram q)
    (hYColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ Y, ∃ c, IsInfinityColimit p c)
    (hLex : IsLeftExact F)
    (hPresColim : ∀ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Y,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F))
    {n : ℕ} (hn : 2 ≤ n)
    (hEssPrev : ∀ y : X _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) y →
      (mapHomotopyCategory F).essImage (HomotopyCategory.mk y))
    (hTrunc : ∀ x : X _⦋0⦌, ∃ (u : X _⦋0⦌) (η : Edge x u),
      IsTruncatedObject ((n : ℤ) - 1) u ∧ IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) η)
    (hDeloop : ∀ (u : X _⦋0⦌), IsTruncatedObject ((n : ℤ) - 1) u →
      let Xu := simplicialOvercategory (SSet.const u : (Δ[0] : SSet.{u}) ⟶ X)
      ∀ (x' : Xu _⦋0⦌) (t' : Xu _⦋0⦌) (q : Edge x' t'),
        IsFinal Xu t' →
        IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) q →
        IsTruncatedObject (n : ℤ) x' →
        ∃ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Xu),
          IsPullbackSquare σ ∧
          Nonempty (HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅
            HomotopyCategory.mk x') ∧
          IsFinal Xu (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsFinal Xu (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
          IsTruncatedObject ((n : ℤ) + 1) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ∧
          ∃ s : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))
              (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)),
            IsNConnective (2 : WithBot (WithTop ℕ)) s)
    (x : X _⦋0⦌) (hx : IsTruncatedObject (n : ℤ) x) :
    (mapHomotopyCategory F).essImage (HomotopyCategory.mk x) := by
  let := hX.quasicategory
  obtain ⟨u, η, huTrunc, hηConn⟩ := hTrunc x
  obtain ⟨vObj, ⟨isoU⟩⟩ := hEssPrev u huTrunc
  induction vObj using HomotopyCategory.rec with
  | mk v =>
    change HomotopyCategory.mk (F.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk u at isoU
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (homMk η ≫ isoU.inv)
    change Edge x (F.app (op ⦋0⦌) v) at e
    have hFvTrunc : IsTruncatedObject ((n : ℤ) - 1) (F.app (op ⦋0⦌) v) :=
      (isTruncatedObject_iff_of_iso isoU ((n : ℤ) - 1)).2 huTrunc
    have heConn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) e :=
      isNConnective_of_postcomp_iso he.symm hηConn
    -- Lift `x` to `x' = overcategoryVertex e` in `X_{/F(v)}`.
    let Xv := simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ X)
    let Yv := simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y)
    let : Xv.Quasicategory := quasicategory_simplicialOvercategory _
    let : Yv.Quasicategory := quasicategory_simplicialOvercategory _
    let x' : Xv _⦋0⦌ := overcategoryVertex e
    let t' : Xv _⦋0⦌ := overcategoryVertex (Edge.id (F.app (op ⦋0⦌) v))
    have ht' : IsFinal Xv t' := isFinal_overcategoryVertex_id (F.app (op ⦋0⦌) v)
    have hx'Trunc : IsTruncatedObject (n : ℤ) x' := by
      change IsTruncatedObject (n : ℤ) (overcategoryVertex e)
      rw [← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
      exact (isTruncatedObject_source_iff_isTruncatedMorphism
        (hFvTrunc.mono (by omega)) e).1 hx
    obtain ⟨qHom, hqHom⟩ := exists_sourceHom_eq (f := e) (g := Edge.id (F.app (op ⦋0⦌) v))
      (homMk e) (by simp)
    obtain ⟨q, hqEdge⟩ := exists_edge_of_homotopyCategory_hom qHom
    change Edge x' t' at q
    change homMk q = qHom at hqEdge
    have hqHom' : sourceHom (f := e) (g := Edge.id (F.app (op ⦋0⦌) v)) (homMk q) = homMk e := by
      rw [hqEdge]; exact hqHom
    have hqConn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) q := by
      rw [isNConnective_iff_map_sliceProjection _ hX.exists_isInfinityColimit q]
      rw [sourceHom_homMk] at hqHom'
      let isoSrc : HomotopyCategory.mk x ≅
          HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌) x') :=
        eqToIso (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex e).symm)
      let isoTgt : HomotopyCategory.mk (F.app (op ⦋0⦌) v) ≅
          HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌) t') :=
        eqToIso (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex (Edge.id _)).symm)
      have hSq : AreHomotopic (SSet.yonedaEquiv.symm e.edge)
          (SSet.yonedaEquiv.symm (q.map (simplicialOvercategoryProjection _)).edge) := by
        refine areHomotopic_of_commSq isoSrc isoTgt ?_
        have h1 := congrArg (· ≫ isoTgt.hom) hqHom'.symm
        dsimp only [isoSrc, isoTgt] at h1 ⊢
        simpa [Category.assoc] using h1
      exact (isNConnective_iff_of_areHomotopic hSq _).1 heConn
    -- Obtain the gerbe delooping pullback square in `X_{/F(v)}`.
    obtain ⟨σ, hσ, ⟨isoX'⟩, ht₁, ht₂, hw, s, hs⟩ :=
      hDeloop (F.app (op ⦋0⦌) v) hFvTrunc x' t' q ht' hqConn hx'Trunc
    -- Build finite limits and simplicial colimits in `Y_{/v}`.
    have hYvLim : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Yv),
        ∃ r : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Yv,
          simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ r = d ∧ IsLimitDiagram r := by
      intro K _ d
      have : (simplicialJoin K (Δ[0] : SSet.{u})).Finite := finite_rightCone K
      obtain ⟨r, hr, hlim⟩ := hYLim _ (overcategoryJoinDiagram _ d)
      obtain ⟨c, hc, -, hclim⟩ := exists_limitDiagram_overcategory _ d hr hlim
      exact ⟨c, hc, hclim⟩
    have hYvColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ Yv,
        ∃ c : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ Yv,
          simplicialJoinInl (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ c = d ∧
            IsColimitDiagram c := by
      intro d
      obtain ⟨c, hc, -⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y) d (hYColim _)
      refine ⟨(simplicialUndercategoryVertexEquiv d c).val,
        (simplicialUndercategoryVertexEquiv d c).property,
        (isInfinityColimit_iff_isColimitDiagram d c).1 hc⟩
    -- Apply `mem_essImage_of_gerbe_pullback` to `pointSliceMap F v`.
    have hEssCorner : (mapHomotopyCategory (pointSliceMap F v)).essImage
        (HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) :=
      SimplicialMap.IsFullyFaithful.mem_essImage_of_gerbe_pullback
        (hX.overcategory (F.app (op ⦋0⦌) v))
        (hF.isFullyFaithful_pointSliceMap v) hYvLim hYvColim
        (hLex.isLeftExact_pointSliceMap hYLim v)
        (pointSliceMap_preserves_simplicialColimits hYColim F hPresColim v)
        (k := (n : ℤ)) (by omega)
        (fun y hy ↦ SimplicialMap.IsFullyFaithful.essSurj_truncated_pointSliceMap hF hEssPrev
          hFvTrunc y hy)
        hσ ht₁ ht₂ hs hw
    have hEssX' : (mapHomotopyCategory (pointSliceMap F v)).essImage (HomotopyCategory.mk x') :=
      Functor.essImage.ofIso isoX' hEssCorner
    -- Project back to `X` along `simplicialOvercategoryProjection`.
    obtain ⟨yObj, ⟨isoY⟩⟩ := hEssX'
    induction yObj using HomotopyCategory.rec with
    | mk y' =>
      let πX := simplicialOvercategoryProjection (SSet.const (F.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ X)
      let πY := simplicialOvercategoryProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y)
      have hProjImg : πX.app (op ⦋0⦌) ((pointSliceMap F v).app (op ⦋0⦌) y') =
          F.app (op ⦋0⦌) (πY.app (op ⦋0⦌) y') := by
        change (pointSliceMap F v ≫ πX).app (op ⦋0⦌) y' = (πY ≫ F).app (op ⦋0⦌) y'
        rw [pointSliceMap_projection]
      have hx'Proj : πX.app (op ⦋0⦌) x' = x :=
        simplicialOvercategoryProjection_overcategoryVertex e
      refine ⟨HomotopyCategory.mk (πY.app (op ⦋0⦌) y'), ⟨?_⟩⟩
      exact eqToIso (congrArg HomotopyCategory.mk hProjImg.symm) ≪≫
        (mapHomotopyCategory πX).mapIso isoY ≪≫
        eqToIso (congrArg HomotopyCategory.mk hx'Proj)

/-- **Inductive assembly for HTT Proposition 6.3.6.6.** For a geometric morphism
`f : GeometricMorphism.{u, u + 1} X Y` whose inverse image `f.inverseImage` is fully faithful and
essentially surjective on `1`-truncated objects, `f.inverseImage` is essentially surjective on
`n`-truncated objects for every `n : ℤ`, provided `X` admits `(k - 1)`-truncations with
`k`-connective units and gerbe delooping in point slices `X_{/u}` (`u` `(k - 1)`-truncated) for
every `k ≥ 2`. -/
theorem GeometricMorphism.essSurj_truncated_of_truncation_and_delooping
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss1 : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hTrunc : ∀ (k : ℕ), 2 ≤ k → ∀ x : X _⦋0⦌, ∃ (u : X _⦋0⦌) (η : Edge x u),
      IsTruncatedObject ((k : ℤ) - 1) u ∧ IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) η)
    (hDeloop : ∀ (k : ℕ), 2 ≤ k → ∀ (u : X _⦋0⦌), IsTruncatedObject ((k : ℤ) - 1) u →
      let Xu := simplicialOvercategory (SSet.const u : (Δ[0] : SSet.{u + 1}) ⟶ X)
      ∀ (x' : Xu _⦋0⦌) (t' : Xu _⦋0⦌) (q : Edge x' t'),
        IsFinal Xu t' →
        IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) q →
        IsTruncatedObject (k : ℤ) x' →
        ∃ (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Xu),
          IsPullbackSquare σ ∧
          Nonempty (HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ≅
            HomotopyCategory.mk x') ∧
          IsFinal Xu (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsFinal Xu (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧
          IsTruncatedObject ((k : ℤ) + 1) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ∧
          ∃ s : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))
              (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)),
            IsNConnective (2 : WithBot (WithTop ℕ)) s)
    (n : ℤ) (x : X _⦋0⦌) (hx : IsTruncatedObject n x) :
    (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x) := by
  have hX : ConnectivityAmbient X := f.sourceTopos.connectivityAmbient
  have hY : ConnectivityAmbient Y := f.targetTopos.connectivityAmbient
  let := hX.quasicategory
  let := hY.quasicategory
  have hNat : ∀ m : ℕ, ∀ y : X _⦋0⦌, IsTruncatedObject (m : ℤ) y →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      exact hEss1 y (hy.mono (by omega))
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        exact hEss1
      · intro y hy
        have h2 : 2 ≤ m + 1 := by omega
        have hPrev : ∀ z : X _⦋0⦌, IsTruncatedObject (((m + 1 : ℕ) : ℤ) - 1) z →
            (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk z) := by
          intro z hz
          have hEq : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
          exact ih z (hEq ▸ hz)
        exact SimplicialMap.IsFullyFaithful.essSurj_truncated_step hX hFF
          hY.exists_isLimitDiagram hY.exists_isInfinityColimit f.leftExact
          (fun c hc ↦ f.adjunction.isColimitDiagram_comp c hc)
          h2 hPrev (hTrunc (m + 1) h2) (hDeloop (m + 1) h2) y hy
  by_cases hn : n ≤ 1
  · exact hEss1 x (hx.mono hn)
  · have hEq : (n.toNat : ℤ) = n := by omega
    exact hNat n.toNat x (hEq.symm ▸ hx)

end InductiveAssembly

end

end HigherToposTheory
