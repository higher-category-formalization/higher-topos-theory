module

public import HigherToposTheory.Chapter5.PresheafUniversalProperty
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.ZeroToposClassification
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
public import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
public import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
public import HigherToposTheory.Chapter6.CompactSubobjectStability.SliceLiftCofinality
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability

import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.PullbackStableArrowClasses
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Stability of compact objects under subobjects and finite limits

This module formalizes
[HTT Lemma 6.4.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=663)
(April 9, 2017, printed pp. 645–646, §6.4.3):

> Let `X` be a presentable ∞-category in which colimits are universal. There exists a regular
> cardinal `τ` such that `X` is `τ`-accessible, and the full subcategory `X^τ ⊆ X` spanned by the
> `τ`-compact objects is stable under the formation of subobjects and finite limits.

## Proof structure

1. Fix a regular cardinal `κ` witnessing that `X` is `κ`-accessible via a `u`-small fully faithful
   generator `f : B ⟶ X` of `κ`-compact objects.
2. For each `b : B _⦋0⦌`, isomorphism classes of subobjects of `f(b)` form a `u`-small type
   (`small_subobjectIsoClasses`), and every object of `X` is `ρ`-compact for some regular cardinal
   `ρ ≥ κ` (`IsKappaAccessibleQuasicategory.exists_compact_rank`). Choosing a regular cardinal
   `τ = Order.succ (2 ^ μ)` sharply above `κ` (`HasSharpCardinalBound κ τ`), strictly above `ℵ₀`,
   above the size of `B` (`IsKappaSmall B τ`), and above the compactness ranks of all subobjects
   of every generator `f(b)`:
   * `X` is `τ`-accessible by HTT Proposition 5.4.2.9
     (`IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound`).
   * `X^τ` is stable under `κ`-small (hence finite) limits by HTT Proposition 5.4.7.4
     (`IsKappaCompactObject.of_isLimitDiagram_finite`).
3. For subobject stability of `X^τ`, given `x ∈ X^τ` and a monomorphism `m : u ↣ x`
   (all but the first step are `IsKappaCompactObject.of_monomorphism_of_retract_colimit`, for an
   arbitrary `τ`-small diagram `L ⟶ X`):
   * Write `x` as a retract of the colimit `y` of a `τ`-small `κ`-filtered poset diagram
     `dP ≫ f : L ⟶ X` (`exists_retract_of_smallSubdiagramColimit`).
   * Pull `m` back along the retraction `y ⟶ x` via `SlicePullback`: the pullback `m' : u' ↣ y`
     is a monomorphism (`IsLimitDiagram.isTruncatedMorphism_of_pullback`) and `u` is a retract
     of `u'` (`SlicePullback.exists_hom_object`).
   * Extend `m' : u' ↣ y` to a Cartesian transformation `β : L▷ ⟶ Fun(Δ¹, X)` over the colimit
     cone `cP : L▷ ⟶ X` (`exists_isCartesianTransformation_of_apex`).
   * By universality of small colimits (`hasUniversalColimitsOfShape_iff_cartesianTransformation`),
     `β ≫ arrowEndpoint X 0 : L▷ ⟶ X` is a `τ`-small colimit diagram with apex `u'`. Each base
     vertex pulls back along `m'` into a generator `f(dP l)` via a monomorphism, hence is
     `τ`-compact by the choice of `τ`. By HTT Corollary 5.3.4.15
     (`IsKappaCompactObject.of_isColimitDiagram_smallCardinal`), `u'` is `τ`-compact, and so is
     its retract `u` (`IsKappaCompactObject.of_retract`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
  IsWeaklyContractible
open scoped Cardinal Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **HTT Definition 5.5.0.1.** An ∞-category `X : SSet.{u + 1}` is presentable if it admits all
`u`-small colimits and is `κ`-accessible for some cardinal `κ : Cardinal.{u}`. -/
@[expose] def IsPresentableQuasicategoryAtSuccessor (X : SSet.{u + 1}) : Prop :=
  PresheafUniversalProperty.AdmitsSmallColimits.{u} X ∧
    ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ

section SubobjectStabilityHelpers

/-- Monomorphisms depend only on the underlying 1-simplex. -/
private theorem isMonomorphism_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (h : e.edge = e'.edge) (he : IsMonomorphism e) : IsMonomorphism e' := by
  have hx : x = x' := e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e'.src_eq)
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e'.tgt_eq)
  subst hx; subst hy
  exact (SSet.Edge.ext h) ▸ he

/-- Pulling back a monomorphism `m : u ↣ x` along a retraction `r : y ⟶ x` of `x` yields a
monomorphism `m' : u' ↣ y` of which `u` is a retract in `X.HomotopyCategory`. -/
private theorem exists_monomorphism_retract_pullback {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    {u x y : X _⦋0⦌} (m : SSet.Edge u x) (hm : IsMonomorphism m)
    (rX : Retract (SSet.HomotopyCategory.mk x) (SSet.HomotopyCategory.mk y)) :
    ∃ (u' : X _⦋0⦌) (m' : SSet.Edge u' y),
      IsMonomorphism m' ∧
      Nonempty (Retract (SSet.HomotopyCategory.mk u) (SSet.HomotopyCategory.mk u')) := by
  obtain ⟨eR, heR⟩ := exists_edge_of_homotopyCategory_hom rX.r
  let eR' : SSet.Edge y x := eR.ofEq rfl rfl
  have heR' : SSet.HomotopyCategory.homMk eR' = rX.r := heR
  obtain ⟨P⟩ := nonempty_slicePullback hp eR'
  let vm : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
    overcategoryVertex m
  let vm' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
    P.functor.app (op ⦋0⦌) vm
  let u' : X _⦋0⦌ := (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).app
    (op ⦋0⦌) vm'
  let m' : SSet.Edge u' y := overVertexEdgeStruct y vm'
  -- `m'` is a monomorphism because it is the pullback of `m` along `eR'`.
  have hm' : IsMonomorphism m' := by
    let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
      IntervalCorrespondence.intervalEdge vm ≫ P.square
    have hLim : IsLimitDiagram (arrowCoherentSquare F) :=
      (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 (P.isCartesianEdge_square vm)
    have hTgtEdge : (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).edge =
        m.edge := by
      have h1 : F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (overcategoryArrow (SSet.const x)).app (op ⦋0⦌) vm := by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_zero_eq_const]
        dsimp only [F]
        have hδ : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge vm =
            SSet.const vm ≫ SSet.ι₁ := by
          apply SSet.yonedaEquiv.injective
          apply Prod.ext
          · rfl
          · apply stdSimplex.obj₀Equiv.injective; rfl
        rw [← Category.assoc, hδ, Category.assoc, P.square_one, SSet.const_comp,
          SSet.yonedaEquiv_symm_zero]
      rw [h1, arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex]
    have hSrcEdge : (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge =
        m'.edge := by
      have h0 : F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (overcategoryArrow (SSet.const y)).app (op ⦋0⦌) vm' := by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const]
        dsimp only [F]
        have hδ : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge vm =
            SSet.const vm ≫ SSet.ι₀ := by
          apply SSet.yonedaEquiv.injective
          apply Prod.ext
          · rfl
          · apply stdSimplex.obj₀Equiv.injective; rfl
        rw [← Category.assoc, hδ, Category.assoc, P.square_zero, SSet.const_comp,
          SSet.yonedaEquiv_symm_zero]
        rfl
      rw [h0, arrowVertexEdge_overcategoryArrow]
    have hTgtMono : IsMonomorphism (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
      isMonomorphism_of_edge_eq hTgtEdge.symm hm
    have hSrcMono : IsMonomorphism (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
      hLim.isTruncatedMorphism_of_pullback hTgtMono
    exact isMonomorphism_of_edge_eq hSrcEdge hSrcMono
  -- `u` is a retract of `u'` by the universal property of the pullback square `u' = y ×_x u`.
  have hProjVm : (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app
      (op ⦋0⦌) vm = u := by
    have h1 := overVertexEdgeStruct_overcategoryVertex m
    exact ((overVertexEdgeStruct x vm).src_eq.symm.trans (congrArg (X.δ 1) h1)).trans m.src_eq
  let φ : SSet.HomotopyCategory.mk u ⟶ SSet.HomotopyCategory.mk y :=
    SSet.HomotopyCategory.homMk m ≫ rX.i
  let ψ : SSet.HomotopyCategory.mk u ⟶
      SSet.HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) vm) :=
    eqToHom (congrArg SSet.HomotopyCategory.mk hProjVm.symm)
  have hOverM : ψ ≫ SSet.HomotopyCategory.homMk (overVertexEdgeStruct x vm) =
      SSet.HomotopyCategory.homMk m := by
    have hAux : ∀ {a b : X _⦋0⦌} (h : a = b) (e : SSet.Edge a x),
        eqToHom (congrArg SSet.HomotopyCategory.mk h.symm) ≫ SSet.HomotopyCategory.homMk e =
          SSet.HomotopyCategory.homMk (e.ofEq h rfl) := by
      rintro _ _ rfl e
      rw [eqToHom_refl, Category.id_comp]
      rfl
    have hEq : (overVertexEdgeStruct x vm).ofEq hProjVm rfl = m :=
      SSet.Edge.ext (overVertexEdgeStruct_overcategoryVertex m)
    exact (hAux hProjVm (overVertexEdgeStruct x vm)).trans (congrArg SSet.HomotopyCategory.homMk hEq)
  have hφψ : φ ≫ SSet.HomotopyCategory.homMk eR' =
      ψ ≫ SSet.HomotopyCategory.homMk (overVertexEdgeStruct x vm) := by
    dsimp only [φ]
    rw [Category.assoc, heR', rX.retract, Category.comp_id, hOverM]
  obtain ⟨χ, _, hχψ⟩ := P.exists_hom_object vm φ ψ hφψ
  refine ⟨u', m', hm', ⟨{
    i := χ
    r := SSet.HomotopyCategory.homMk (P.edge vm) ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hProjVm)
    retract := by
      rw [← Category.assoc, hχψ]
      dsimp only [ψ]
      simp }⟩⟩

/-- Let `x` be a retract of the colimit `y` of a `u`-small and `τ`-small diagram `L ⟶ X`, and
suppose that every subobject of every value of the diagram is `τ`-compact. If small colimits in `X`
are universal, then every subobject of `x` is `τ`-compact: its pullback to `y` is the colimit of
its pullbacks to the values of the diagram. -/
theorem IsKappaCompactObject.of_monomorphism_of_retract_colimit {X L : SSet.{u + 1}}
    [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {τ : Cardinal.{u}} (hColτ : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ)
    (hLN : HasCardinalLT L.N τ) (cP : simplicialRightCone L ⟶ X) (hcPcol : IsColimitDiagram cP)
    (hSub : ∀ (l : L _⦋0⦌) (w : X _⦋0⦌)
      (m : SSet.Edge w ((simplicialRightConeDiagram.app L ≫ cP).app (op ⦋0⦌) l)),
      IsMonomorphism m → IsKappaCompactObject.{u + 1, u, u} τ w)
    {u x : X _⦋0⦌} (m : SSet.Edge u x) (hm : IsMonomorphism m)
    (rX : Retract (SSet.HomotopyCategory.mk x) (SSet.HomotopyCategory.mk (colimitConeApex cP))) :
    IsKappaCompactObject.{u + 1, u, u} τ u := by
  let y : X _⦋0⦌ := colimitConeApex cP
  -- Step 1: Pull `m : u ↣ x` back along the retraction `y ⟶ x` to get `m' : u' ↣ y` with `u` a
  -- retract of `u'`.
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv L).1
  obtain ⟨u', m', hm', ⟨rU⟩⟩ := exists_monomorphism_retract_pullback hp m hm rX
  suffices hu' : IsKappaCompactObject.{u + 1, u, u} τ u' from hu'.of_retract rU
  -- Step 2: Extend `m' : u' ↣ y` to a Cartesian transformation `β : L▷ ⟶ Fun(Δ¹, X)` over `cP`.
  let vm' : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌ :=
    (arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm m'.edge)
  have hvm'_edge : (arrowVertexEdge vm').edge = m'.edge := by
    have hEq : arrowVertexEquiv X vm' = SSet.yonedaEquiv.symm m'.edge :=
      Equiv.apply_symm_apply _ _
    change SSet.yonedaEquiv (arrowVertexEquiv X vm') = m'.edge
    rw [hEq, Equiv.apply_symm_apply]
  let fm' : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := SSet.const vm'
  have hfm'_tgt : fm' ≫ arrowEndpoint X 1 = simplicialJoinInr L (Δ[0] : SSet.{u + 1}) ≫ cP := by
    apply SSet.yonedaEquiv.injective
    have hLHS : SSet.yonedaEquiv (fm' ≫ arrowEndpoint X 1) = y := by
      change (arrowEndpoint X 1).app (op ⦋0⦌) vm' = y
      exact ((arrowVertexEdge vm').tgt_eq.symm.trans (congrArg (X.δ 0) hvm'_edge)).trans m'.tgt_eq
    have hRHS : SSet.yonedaEquiv (simplicialJoinInr L (Δ[0] : SSet.{u + 1}) ≫ cP) = y := rfl
    exact hLHS.trans hRHS.symm
  obtain ⟨β, hβCart, hβTgt, hβApex⟩ := exists_isCartesianTransformation_of_apex hp cP fm' hfm'_tgt
  -- Step 3: By universal small colimits, `β ≫ arrowEndpoint X 0 : L▷ ⟶ X` is a colimit diagram.
  have hColimL : ∀ d : L ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hqbase, hqcol⟩ := hColim d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqbase⟩,
      by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
  have hSourceCol : IsColimitDiagram (β ≫ arrowEndpoint X 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColimL).1 (hUniv L) β hβCart
      (by rwa [hβTgt])
  -- Step 4: Identify the apex of `β ≫ arrowEndpoint X 0` with `u'`.
  have hApexEq : colimitConeApex (β ≫ arrowEndpoint X 0) = u' := by
    change SSet.yonedaEquiv (simplicialJoinInr L (Δ[0] : SSet.{u + 1}) ≫ (β ≫ arrowEndpoint X 0)) = u'
    have hApex0 : simplicialJoinInr L (Δ[0] : SSet.{u + 1}) ≫ β = fm' := hβApex
    rw [← Category.assoc, hApex0]
    change (arrowEndpoint X 0).app (op ⦋0⦌) vm' = u'
    exact ((arrowVertexEdge vm').src_eq.symm.trans (congrArg (X.δ 1) hvm'_edge)).trans m'.src_eq
  -- Step 5: Show every base vertex of `β ≫ arrowEndpoint X 0` is a subobject of `cP(l)`,
  -- hence `τ`-compact.
  have hBaseComp (l : L _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialRightConeDiagram.app L ≫ (β ≫ arrowEndpoint X 0)).app (op ⦋0⦌) l) := by
    let leg : (Δ[1] : SSet.{u + 1}) ⟶ simplicialJoin L (Δ[0] : SSet.{u + 1}) := rightConeLeg l
    let F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := leg ≫ β
    have hFCart : IsCartesianEdge (arrowEndpoint X 1) F :=
      (isCartesianTransformation_iff_cartesianEdges β).1 hβCart leg
    have hFLim : IsLimitDiagram (arrowCoherentSquare F) :=
      (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hFCart
    have hLeg0 : stdSimplex.δ (1 : Fin 2) ≫ leg =
        SSet.const l ≫ simplicialJoinInl L (Δ[0] : SSet.{u + 1}) := by
      dsimp only [leg, rightConeLeg]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        have hδ : stdSimplex.δ (1 : Fin 2) =
            stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
          congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        exact hδ.trans (simplicialJoinStdIso_inl 0 0).symm
      rw [h1, simplicialJoinInl_naturality]
    have hLeg1 : stdSimplex.δ (0 : Fin 2) ≫ leg = simplicialJoinInr L (Δ[0] : SSet.{u + 1}) := by
      dsimp only [leg, rightConeLeg]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        have hδ : stdSimplex.δ (0 : Fin 2) =
            stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
          congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        exact hδ.trans (simplicialJoinStdIso_inr 0 0).symm
      rw [h1, simplicialJoinInr_naturality, Category.id_comp]
    have hF1 : F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = vm' := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_zero_eq_const]
      dsimp only [F]
      have hApex0 : simplicialJoinInr L (Δ[0] : SSet.{u + 1}) ≫ β = fm' := hβApex
      rw [← Category.assoc, hLeg1, hApex0, SSet.yonedaEquiv_symm_zero]
    have hF1Mono : IsMonomorphism (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
      rw [hF1]
      exact isMonomorphism_of_edge_eq hvm'_edge.symm hm'
    have hF0Mono : IsMonomorphism (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
      hFLim.isTruncatedMorphism_of_pullback hF1Mono
    have hF0 : F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInl L (Δ[0] : SSet.{u + 1}) ≫ β).app (op ⦋0⦌) l := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const]
      dsimp only [F]
      rw [← Category.assoc, hLeg0, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    let eL := arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have hSrcL : (arrowEndpoint X 0).app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        (simplicialRightConeDiagram.app L ≫ (β ≫ arrowEndpoint X 0)).app (op ⦋0⦌) l := by
      rw [hF0]; rfl
    have hTgtL : (arrowEndpoint X 1).app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        (simplicialRightConeDiagram.app L ≫ cP).app (op ⦋0⦌) l := by
      rw [hF0]
      change ((simplicialJoinInl L (Δ[0] : SSet.{u + 1}) ≫ β) ≫ arrowEndpoint X 1).app (op ⦋0⦌) l = _
      rw [Category.assoc, hβTgt]
      rfl
    let mL : SSet.Edge
        ((simplicialRightConeDiagram.app L ≫ (β ≫ arrowEndpoint X 0)).app (op ⦋0⦌) l)
        ((simplicialRightConeDiagram.app L ≫ cP).app (op ⦋0⦌) l) :=
      eL.ofEq hSrcL hTgtL
    have hmL : IsMonomorphism mL := isMonomorphism_of_edge_eq (e := eL) rfl hF0Mono
    exact hSub l _ mL hmL
  -- Step 6: Apply HTT Corollary 5.3.4.15
  -- (`IsKappaCompactObject.of_isColimitDiagram_smallCardinal`).
  have hCompApex := IsKappaCompactObject.of_isColimitDiagram_smallCardinal
    hColτ hLN (β ≫ arrowEndpoint X 0) hSourceCol hBaseComp
  exact hApexEq ▸ hCompApex

/-- Subobject stability of `X^τ`: if `X` is a `κ`-accessible quasicategory with all small colimits
and universal small colimits, witnessed by `f : B ⟶ X`, and `τ` is a regular cardinal with
`HasSharpCardinalBound κ τ` such that every subobject of every generator `f(b)` is `τ`-compact,
then every subobject of a `τ`-compact object is `τ`-compact. -/
theorem IsKappaCompactObject.of_monomorphism {X B : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : HasSharpCardinalBound κ τ)
    (f : B ⟶ X)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (_ : IsKappaFiltered J κ) (d : J ⟶ B) (c : simplicialRightCone J ⟶ X),
      simplicialRightConeDiagram.app J ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
        SSet.HomotopyCategory.mk x))
    (hSubGen : ∀ (b : B _⦋0⦌) (w : X _⦋0⦌) (m : SSet.Edge w (f.app (op ⦋0⦌) b)),
      IsMonomorphism m → IsKappaCompactObject.{u + 1, u, u} τ w)
    {u x : X _⦋0⦌} (m : SSet.Edge u x) (hm : IsMonomorphism m)
    (hx : IsKappaCompactObject.{u + 1, u, u} τ x) :
    IsKappaCompactObject.{u + 1, u, u} τ u := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  -- Write `x` as a retract of a `τ`-small `κ`-filtered poset colimit `y` of generators.
  obtain ⟨P, hPP, hPcard, hPfilt, dP, cP, hcPbase, hcPcol, ⟨rX⟩⟩ :=
    exists_retract_of_smallSubdiagramColimit hCol hτ hκτ f hComp hGen hx
  let : PartialOrder P := hPP
  let L : SSet.{u + 1} := nerve (ULift.{u + 1} P)
  let : FunctorToTypes.Small.{u} L := small_nerve_liftedPoset P
  have hLN : HasCardinalLT L.N τ :=
    hasCardinalLT_nerve_of_partialOrder hτ.aleph0_le
      (hPcard.of_injective ULift.down ULift.down_injective)
  -- Every value of the diagram is a generator, so its subobjects are `τ`-compact.
  refine IsKappaCompactObject.of_monomorphism_of_retract_colimit hColim hUniv
    (hCol.of_le hτ hκτ.le) hLN cP hcPcol (fun l w m' hm' ↦ ?_) m hm rX
  have hl : (simplicialRightConeDiagram.app L ≫ cP).app (op ⦋0⦌) l =
      f.app (op ⦋0⦌) (dP.app (op ⦋0⦌) l) := by rw [hcPbase]; rfl
  exact hSubGen (dP.app (op ⦋0⦌) l) w (m'.ofEq rfl hl) (isMonomorphism_of_edge_eq (e := m') rfl hm')

end SubobjectStabilityHelpers

section MainTheorem

/-- **HTT Lemma 6.4.3.5.** Let `X : SSet.{u + 1}` be a presentable ∞-category in which small
colimits are universal. Then there exists a regular cardinal `τ : Cardinal.{u}` such that:
1. `X` is `τ`-accessible (`IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ`);
2. the `τ`-compact objects of `X` are stable under subobjects (if `m : u ↣ x` is a monomorphism
   and `x` is `τ`-compact, then `u` is `τ`-compact); and
3. the `τ`-compact objects of `X` are stable under finite limits (for every finite simplicial set
   `K` and limit diagram `c : K◁ ⟶ X` whose vertices are `τ`-compact, the limit apex is
   `τ`-compact). -/
theorem exists_regularCardinal_accessible_stable_subobjects_finiteLimits
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      (∀ {u x : X _⦋0⦌} (m : SSet.Edge u x), IsMonomorphism m →
        IsKappaCompactObject.{u + 1, u, u} τ x → IsKappaCompactObject.{u + 1, u, u} τ u) ∧
      (∀ {K : SSet.{u + 1}} [K.Finite] (c : simplicialLeftCone K ⟶ X),
        IsLimitDiagram c →
        (∀ k : K _⦋0⦌,
          IsKappaCompactObject.{u + 1, u, u} τ
            ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
        IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  obtain ⟨hColim, κ, hAcc⟩ := hPres
  have hAcc' := hAcc
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc'
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  let : Small.{u} (B _⦋0⦌) := hSmallB (op ⦋0⦌)
  -- Bound the size of `B`.
  obtain ⟨σB, hσBreg, hσB₀, hBsmall⟩ := exists_isKappaSmall_of_small B
  -- For each generator `b : B _⦋0⦌`, collect a `u`-small set of subobject representatives of `f(b)`
  -- and bound their compactness ranks.
  have hSub (b : B _⦋0⦌) := small_subobjectIsoClasses hAcc (f.app (op ⦋0⦌) b)
  let J (b : B _⦋0⦌) : Type u := (hSub b).choose
  let subRep (b : B _⦋0⦌) : J b → X _⦋0⦌ := (hSub b).choose_spec.choose
  have hSubSpec (b : B _⦋0⦌) := (hSub b).choose_spec.choose_spec
  have hRank (b : B _⦋0⦌) (j : J b) := hAcc.exists_compact_rank (subRep b j)
  let ρ (b : B _⦋0⦌) (j : J b) : Cardinal.{u} := (hRank b j).choose
  have hρSpec (b : B _⦋0⦌) (j : J b) := (hRank b j).choose_spec
  let ρB (b : B _⦋0⦌) : Cardinal.{u} := ⨆ j : J b, ρ b j
  let supSub : Cardinal.{u} :=
    ⨆ s : Shrink.{u} (B _⦋0⦌), ρB ((equivShrink.{u} (B _⦋0⦌)).symm s)
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ (max σB supSub))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hτReg : τ.IsRegular :=
    Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hτ₀ : Cardinal.aleph0 < τ :=
    lt_of_le_of_lt (le_trans hμ₀ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hκμ : κ ≤ μ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hκτ : HasSharpCardinalBound κ τ := hasSharpCardinalBound_succ_two_pow hκμ hμ₀
  have hσBτ : σB ≤ τ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_trans (Cardinal.cantor μ).le (Order.le_succ _))
  have hBτ : IsKappaSmall B τ := lt_of_lt_of_le hBsmall (Cardinal.lift_le.2 hσBτ)
  have hSubGen (b : B _⦋0⦌) (w : X _⦋0⦌) (m : SSet.Edge w (f.app (op ⦋0⦌) b))
      (hm : IsMonomorphism m) : IsKappaCompactObject.{u + 1, u, u} τ w := by
    obtain ⟨j, ⟨eW⟩⟩ := (hSubSpec b).2 w m hm
    have hρLe : ρ b j ≤ τ := by
      have h1 : ρ b j ≤ ρB b := le_ciSup Cardinal.bddAbove_of_small j
      have h2 : ρB b ≤ supSub := by
        have hbEq : b = (equivShrink.{u} (B _⦋0⦌)).symm (equivShrink.{u} (B _⦋0⦌) b) :=
          ((equivShrink.{u} (B _⦋0⦌)).symm_apply_apply b).symm
        rw [hbEq]
        exact le_ciSup Cardinal.bddAbove_of_small (equivShrink.{u} (B _⦋0⦌) b)
      exact le_trans h1 (le_trans h2
        (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
          (le_trans (Cardinal.cantor μ).le (Order.le_succ _))))
    have hRepτ : IsKappaCompactObject.{u + 1, u, u} τ (subRep b j) :=
      (hρSpec b j).2.2.of_le hτReg hρLe
    exact hRepτ.of_iso eW.symm
  refine ⟨τ, hτReg, hAcc.of_hasSharpCardinalBound hτReg hκτ, ?_, ?_⟩
  · intro u x m hm hx
    exact hx.of_monomorphism hColim hUniv hCol hτReg hκτ f hComp hGen hSubGen m hm
  · intro K _ c hc hBase
    exact IsKappaCompactObject.of_isLimitDiagram_finite
      hCol hτReg hτ₀ hκτ hBτ f hf hComp hGen c hc hBase

/-- Corollary of HTT Lemma 6.4.3.5 under global `HasUniversalColimits X`. -/
theorem exists_regularCardinal_accessible_stable_subobjects_finiteLimits_of_hasUniversalColimits
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasUniversalColimits X) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      (∀ {u x : X _⦋0⦌} (m : SSet.Edge u x), IsMonomorphism m →
        IsKappaCompactObject.{u + 1, u, u} τ x → IsKappaCompactObject.{u + 1, u, u} τ u) ∧
      (∀ {K : SSet.{u + 1}} [K.Finite] (c : simplicialLeftCone K ⟶ X),
        IsLimitDiagram c →
        (∀ k : K _⦋0⦌,
          IsKappaCompactObject.{u + 1, u, u} τ
            ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
        IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))) :=
  exists_regularCardinal_accessible_stable_subobjects_finiteLimits hPres (fun K _ ↦ hUniv K)

end MainTheorem

end

end HigherToposTheory
