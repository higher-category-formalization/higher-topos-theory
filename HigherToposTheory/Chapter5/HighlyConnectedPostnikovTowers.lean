module

public import HigherToposTheory.Chapter1.WellOrderedDiagramLifting
public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter5.PostnikovTowers
public import HigherToposTheory.Chapter6.ConnectiveMorphisms
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
public import HigherToposTheory.Chapter7.PostnikovTowerConvergence
public import HigherToposTheory.Chapter7.SpacesConnectivity
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Category.Preorder
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.PostnikovTowerLimits
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InjectivelyFibrantMapping
import HigherToposTheory.Chapter7.PostnikovTowerLimits
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Highly connected towers, the Remark 5.5.6.27 erratum repair, and strict inverse Kan towers

This module formalizes the corrected mathematics of
[HTT Remark 5.5.6.27](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=518)
(April 9, 2017, printed p. 500), addressing the source erratum recorded in
[Hub #3225](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3225),
together with the native strict inverse Kan-tower and matching-map reduction receivers developed by
`@Yonoha` (Keima Akasaka) on that issue.

## Source erratum and attribution (Hub #3225)

In the printed text of HTT Remark 5.5.6.27 (April 9, 2017, printed p. 500 / PDF p. 518), the
converse asserts that if `X` is a highly connected tower whose underlying pretower is merely
*highly connected*, then `X` is a Postnikov tower; the very next sentence, however, invokes the
strictly stronger hypothesis that the underlying pretower is a *Postnikov pretower*. In addition,
the superscript `op` is omitted on `N(ℤ_{≥ 0})` in the definition of a highly connected pretower
and on `N(ℤ_{≥ 0}^∞)` in criterion `(*)`.

All erratum analysis, the discrete `Bool` counterexample, and the native strict inverse-tower and
matching-map receivers below are due to **`@Yonoha` (Keima Akasaka)** on Hub `#3225`:

* Erratum statement, counterexample, and corrected Postnikov-pretower converse:
  [Hub #3225](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3225)
  and
  [#3225#issuecomment-7940480224](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3225#issuecomment-7940480224)
  (0-truncated `Bool`-valued counterexample and swap-repaired Postnikov tower; missing `op`
  notations).
* Ordinary inverse-tower RLP projection lifting adapter:
  [#3225#issuecomment-8042909569](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3225#issuecomment-8042909569)
  (`InverseNatConnectivity.inverseNatTower_projection_hasLiftingProperty`).
* Cofinal tail projection lifting at arbitrary cutoffs `k`:
  [#3225#issuecomment-8043445196](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3225#issuecomment-8043445196)
  (`InverseNatConnectivity.inverseNatTail`, `inverseNatTailLeft`, `inverseNatTail_rightAdjoint`,
  `inverseNatTail_isLimit`, `inverseNatTail_first_leg`,
  `inverseNatTower_tailProjection_hasLiftingProperty`).
* Finite-degree truncation-square ↔ connectivity and boundary-RLP receivers:
  [#3225#issuecomment-8043570301](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3225#issuecomment-8043570301)
  (`isNConnective_of_iso_truncationSquare`, `finite_truncation_unit_isNConnective`,
  `hasLiftingProperty_boundary_of_iso_truncationSquare`,
  `isIso_truncationSquare_of_isNConnective`).
* Strict inverse Kan-tower assembly for criterion `(*)` in `spaces.{u}`:
  [#3225#issuecomment-8043729603](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3225#issuecomment-8043729603)
  (`InverseNatKanTower.step`, `projection_fibration`, `stage`, `kanStep`, `apex`, `projection`,
  `kanStep_hom`, `projection_hom`, `HasIsoTruncationComparison`, `projection_isNConnective`,
  `projection_isIso_truncationComparison`).
* Injectively fibrant matching-map reduction via HTT Proposition A.2.9.24(ii)
  (`HigherToposTheory.Chapter1.WellOrderedDiagramLifting`):
  [#3225#issuecomment-8043847176](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3225#issuecomment-8043847176)
  (`InverseNatKanTower.predecessor`, `predecessor_terminal`,
  `injectivelyFibrant_transition_fibration`).

In addition to mounting those adapted receivers, this module contributes:

1. **Intrinsic ∞-categorical definitions and the corrected converse of HTT Remark 5.5.6.27**
   (in `HigherToposTheory.PostnikovTowers`, for any quasicategory `X : SSet.{u}`):
   * `IsTruncationEquivalence`, `isTruncationEquivalence_iff_isIso_truncationSquare`,
     `IsHighlyConnectedTower`, `IsHighlyConnectedPretower`;
   * `IsPostnikovTower.isHighlyConnectedTower`, `IsPostnikovPretower.isHighlyConnectedPretower`,
     `IsHighlyConnectedTower.isHighlyConnectedPretower_restrict`;
   * `isPostnikovTower_of_isHighlyConnectedTower_of_isPostnikovPretower` (the corrected converse
     using the original `∞ → k → n` 2-simplex);
   * `SatisfiesHighlyConnectedLimitCriterion` (criterion `(*)` with the corrected opposite nerve)
     and `SatisfiesHighlyConnectedLimitCriterion.isPostnikovTower_of_isLimitTower_of_isPostnikovPretower`
     (reduction of HTT Proposition 5.5.6.26 `(2) ⇒ (1)` to `(*)`).
2. **Native ∞-categorical counterexample to the printed converse in `spaces.{u}`**:
   * `collapseBoolTower` (the discrete `Bool`-valued tower collapsing all arrows into stage `0` to
     `true`), proved to be a limit tower (`isLimitTower_collapseBoolTower`), highly connected
     (`isHighlyConnectedTower_collapseBoolTower`), with highly connected underlying pretower
     (`isHighlyConnectedPretower_collapseBoolTower`) and `0`-truncated stages
     (`isTruncatedObject_collapseBoolTower`), yet NOT a Postnikov tower
     (`not_isPostnikovTower_collapseBoolTower`);
   * `swapBoolTower` (replacing only the maps into stage `0` by `Bool.not` on the identical stage
     objects), proved to be a genuine Postnikov limit tower (`isPostnikovTower_swapBoolTower`,
     `isLimitTower_swapBoolTower`).
3. **Combined injectively fibrant inverse-sequence corollaries and comparison bridge**:
   * `InverseNatKanTower.injectivelyFibrant_stage_kanComplex`,
     `injectivelyFibrant_projection_fibration`, `injectivelyFibrant_projection_isNConnective`,
     and `injectivelyFibrant_projection_isIso_truncationComparison` (discharging both the Kan-stage
     and Kan-fibration transition hypotheses from `IsInjectivelyFibrant R`);
   * `InverseNatKanTower.HasIsoTruncationComparison.isTruncationEquivalence` (connecting
     `HasIsoTruncationComparison` to `PostnikovTowers.IsTruncationEquivalence`).

## Scope

This module does NOT claim a full proof of criterion `(*)` in arbitrary presentable ∞-categories
or for arbitrary coherent towers in `spaces.{u}` (rectification from a coherent limit tower in
`N(ℤ_{≥ 0}^∞)^op ⟶ spaces.{u}` to an injectively fibrant strict inverse sequence preserving the
actual apex and transition legs remains a separate formalization step).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
  (exists_edge_of_homotopyCategory_hom opEdgeMap opEdgeMap_comp stdSimplex_opIso_inv_naturality)
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.WellOrderedDiagram
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

/-! ### Part 1: Highly connected towers & pretowers and the corrected Remark 5.5.6.27 converse -/

namespace HigherToposTheory.PostnikovTowers

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- An edge `f : Δ[1] ⟶ X` in an ∞-category `X` induces an equivalence on `n`-truncations
(`τ≤n f(0) → τ≤n f(1)`) when precomposition with `f` induces an isomorphism
`Map_X(f(1), z) ⟶ Map_X(f(0), z)` in `H` for every `n`-truncated object `z` of `X`.

When `f(0)` and `f(1)` admit `n`-truncations (in particular, in every presentable ∞-category),
this is equivalent to invertibility of any induced map `τ≤n f(0) → τ≤n f(1)`
(`isTruncationEquivalence_iff_isIso_truncationSquare`). -/
@[expose]
def IsTruncationEquivalence {X : SSet.{u}} (n : ℕ) (f : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  ∀ z : X _⦋0⦌, IsTruncatedObject (n : ℤ) z →
    IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of H (vtx X z)))

/-- A `τ≤n`-localization morphism is precisely an edge with `n`-truncated target that induces an
equivalence on `n`-truncations. -/
theorem isLocalizationMorphism_truncated_iff {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X) f ↔
      IsTruncatedObject (n : ℤ) (f.app (op ⦋0⦌) (iv 1)) ∧ IsTruncationEquivalence n f :=
  isLocalizationMorphism_iff (truncatedObjectProperty (n : ℤ) X) f

/-- Every `τ≤n`-localization morphism induces an equivalence on `n`-truncations. -/
theorem isTruncationEquivalence_of_isLocalizationMorphism {X : SSet.{u}} [X.Quasicategory]
    {n : ℕ} {f : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X) f) :
    IsTruncationEquivalence n f :=
  ((isLocalizationMorphism_truncated_iff n f).1 hf).2

/-- Monotonicity of `IsTruncationEquivalence`: an `m`-truncation equivalence is an `n`-truncation
equivalence for every `n ≤ m`. -/
theorem IsTruncationEquivalence.mono {X : SSet.{u}} [X.Quasicategory] {n m : ℕ} (hnm : n ≤ m)
    {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsTruncationEquivalence m f) :
    IsTruncationEquivalence n f :=
  fun z hz ↦ hf z (IsTruncatedObject.mono (Int.ofNat_le.2 hnm) hz)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: precomposition in `H` with an isomorphism `e : x ⟶ y` is an isomorphism. -/
private theorem isIso_eHomWhiskerRight_of_isIso {X : SSet.{u}} {x y : X _⦋0⦌}
    (m : eVertex X x ⟶ eVertex X y) [IsIso m] (z : X _⦋0⦌) :
    IsIso (eHomWhiskerRight H m (eVertex X z)) :=
  ⟨⟨eHomWhiskerRight H (inv m) (eVertex X z),
    by rw [← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id],
    by rw [← eHomWhiskerRight_comp, IsIso.hom_inv_id, eHomWhiskerRight_id]⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every equivalence edge in a quasicategory is an `n`-truncation equivalence for every `n : ℕ`. -/
theorem isTruncationEquivalence_of_isEquivalenceEdge {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsEquivalenceEdge f) :
    IsTruncationEquivalence n f := by
  intro z _
  let e : Edge (f.app (op ⦋0⦌) (iv 0)) (f.app (op ⦋0⦌) (iv 1)) := edgeOfSimplicialMap f
  have hiso : IsIso (homMk e) := by
    have step : ∀ {x y : X _⦋0⦌} (e' : Edge x y),
        x = X.δ 1 (SSet.yonedaEquiv f) → y = X.δ 0 (SSet.yonedaEquiv f) →
        e'.edge = SSet.yonedaEquiv f → IsIso (homMk e') := by
      intro x y e' hx hy hedge
      subst hx hy
      have : e' = Edge.mk' (SSet.yonedaEquiv f) := Edge.ext hedge
      rw [this]
      exact hf
    exact step e e.src_eq.symm e.tgt_eq.symm rfl
  have : IsIso (eEdge e) := (isIso_eEdge_iff e).2 hiso
  have hpre : IsIso (eHomWhiskerRight H (eEdge e) (eVertex X z)) :=
    isIso_eHomWhiskerRight_of_isIso (eEdge e) z
  simpa only [e, eEdge, homotopyEnrichmentEdge_raw, eVertex] using hpre

/-- Every degenerate edge is an `n`-truncation equivalence for every `n : ℕ`. -/
theorem isTruncationEquivalence_const {X : SSet.{u}} [X.Quasicategory] (n : ℕ) (x : X _⦋0⦌) :
    IsTruncationEquivalence n (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) :=
  isTruncationEquivalence_of_isEquivalenceEdge n (isEquivalenceEdge_const x)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: convert `IsTruncationEquivalence n` on `SSet.yonedaEquiv.symm e.edge` to
precomposition with `eEdge e`. -/
private theorem isTruncationEquivalence_edge_iff {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    {a b : X _⦋0⦌} (e : Edge a b) :
    IsTruncationEquivalence n (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ z : X _⦋0⦌, IsTruncatedObject (n : ℤ) z →
        IsIso (eHomWhiskerRight H (eEdge e) (eVertex X z)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : X _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (iv 0) = a')
      (hb : f.app (op ⦋0⦌) (iv 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsTruncationEquivalence n f ↔
        ∀ z : X _⦋0⦌, IsTruncatedObject (n : ℤ) z →
          IsIso (eHomWhiskerRight H (eEdge e') (eVertex X z)) := by
    subst a' b'
    rw [← Edge.ext he']
    simp only [IsTruncationEquivalence, eEdge, homotopyEnrichmentEdge_raw, eVertex]
  exact step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **Equivalence with truncation comparison squares.** In any quasicategory `X`, given
`n`-truncation units `ta : a → A`, `tb : b → B` and a comparison edge `e : A → B` with
`homMk ta ≫ homMk e = homMk f ≫ homMk tb`, the edge `f` is an `n`-truncation equivalence
(`IsTruncationEquivalence n`) if and only if `homMk e` is an isomorphism in `hX`. -/
theorem isTruncationEquivalence_iff_isIso_truncationSquare {X : SSet.{u}} [X.Quasicategory]
    (n : ℕ) {a b A B : X _⦋0⦌} (f : Edge a b)
    (ta : Edge a A) (tb : Edge b B) (e : Edge A B)
    (sq : homMk ta ≫ homMk e = homMk f ≫ homMk tb)
    (ha : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X)
      (SSet.yonedaEquiv.symm ta.edge))
    (hb : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X)
      (SSet.yonedaEquiv.symm tb.edge)) :
    IsTruncationEquivalence n (SSet.yonedaEquiv.symm f.edge) ↔ IsIso (homMk e) := by
  let P := truncatedObjectProperty (n : ℤ) X
  have htA : P (HomotopyCategory.mk A) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge P ta).1 ha).1
  have htB : P (HomotopyCategory.mk B) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge P tb).1 hb).1
  have hpreTa : ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) →
      IsIso (eHomWhiskerRight H (eEdge ta) (eVertex X z)) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge P ta).1 ha).2
  have hpreTb : ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) →
      IsIso (eHomWhiskerRight H (eEdge tb) (eVertex X z)) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge P tb).1 hb).2
  have hsqE : eEdge ta ≫ eEdge e = eEdge f ≫ eEdge tb := by
    rw [eEdge_eq ta, eEdge_eq e, eEdge_eq f, eEdge_eq tb]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Functor.map_comp_assoc, sq]
  constructor
  · intro hf
    have hpreF : ∀ z : X _⦋0⦌, P (HomotopyCategory.mk z) →
        IsIso (eHomWhiskerRight H (eEdge f) (eVertex X z)) :=
      (isTruncationEquivalence_edge_iff n f).1 hf
    have hqExist : ∃ q : Edge a B, homMk q = homMk f ≫ homMk tb :=
      exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk tb)
    obtain ⟨q, hq⟩ := hqExist
    have hqE : eEdge q = eEdge f ≫ eEdge tb := by
      rw [eEdge_eq q, eEdge_eq f, eEdge_eq tb]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← Functor.map_comp_assoc, hq]
    have hqLoc : IsLocalizationMorphism P (SSet.yonedaEquiv.symm q.edge) := by
      rw [isLocalizationMorphism_iff_isIso_precompose_edge]
      refine ⟨htB, fun z hz ↦ ?_⟩
      change IsIso (eHomWhiskerRight H (eEdge q) (eVertex X z))
      rw [hqE, eHomWhiskerRight_comp]
      have : IsIso (eHomWhiskerRight H (eEdge tb) (eVertex X z)) := hpreTb z hz
      have : IsIso (eHomWhiskerRight H (eEdge f) (eVertex X z)) := hpreF z hz
      infer_instance
    have hs : homMk ta ≫ homMk e = homMk q := sq.trans hq.symm
    obtain ⟨v, hv⟩ := (hqLoc.bijective_homMk_comp htA).2 (homMk ta)
    change homMk q ≫ v = homMk ta at hv
    refine ⟨⟨v, (ha.bijective_homMk_comp htA).1 ?_,
      (hqLoc.bijective_homMk_comp htB).1 ?_⟩⟩
    · dsimp only
      rw [← Category.assoc, hs, hv, Category.comp_id]
    · dsimp only
      rw [← Category.assoc, hv, hs, Category.comp_id]
  · intro he
    rw [isTruncationEquivalence_edge_iff]
    intro z hz
    have : IsIso (eEdge e) := (isIso_eEdge_iff e).2 he
    have : IsIso (eHomWhiskerRight H (eEdge e) (eVertex X z)) :=
      isIso_eHomWhiskerRight_of_isIso (eEdge e) z
    have hEq := congrArg (fun m ↦ eHomWhiskerRight H m (eVertex X z)) hsqE
    rw [eHomWhiskerRight_comp, eHomWhiskerRight_comp] at hEq
    have : IsIso (eHomWhiskerRight H (eEdge ta) (eVertex X z)) := hpreTa z hz
    have : IsIso (eHomWhiskerRight H (eEdge tb) (eVertex X z)) := hpreTb z hz
    have hLHS : IsIso (eHomWhiskerRight H (eEdge e) (eVertex X z) ≫
        eHomWhiskerRight H (eEdge ta) (eVertex X z)) := inferInstance
    rw [hEq] at hLHS
    exact IsIso.of_isIso_comp_left (eHomWhiskerRight H (eEdge tb) (eVertex X z))
      (eHomWhiskerRight H (eEdge f) (eVertex X z))

set_option backward.isDefEq.respectTransparency false in
/-- Helper: in any 2-simplex `σ : Δ[2] ⟶ X`, precomposition with `d₁ σ` on `Map_X(-, z)` is an
isomorphism iff the composite of precompositions with `d₀ σ` and `d₂ σ` is an isomorphism. -/
private theorem isIso_eHomWhiskerRight_triangle {X : SSet.{u}} [X.Quasicategory]
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (stdSimplex.δ (1 : Fin 3) ≫ σ)))
        (ForgetEnrichment.of H (vtx X z))) ↔
      IsIso (eHomWhiskerRight H
          (eEdge (edgeOfSimplicialMap (stdSimplex.δ (0 : Fin 3) ≫ σ))) (eVertex X z) ≫
        eqToHom (congrArg (fun o ↦ eVertex X o ⟶[H] eVertex X z)
          (show (stdSimplex.δ (0 : Fin 3) ≫ σ).app (op ⦋0⦌) (iv 0) =
            (stdSimplex.δ (2 : Fin 3) ≫ σ).app (op ⦋0⦌) (iv 1) from rfl)) ≫
        eHomWhiskerRight H
          (eEdge (edgeOfSimplicialMap (stdSimplex.δ (2 : Fin 3) ≫ σ))) (eVertex X z)) := by
  let x₀ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 0)
  let x₁ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 1)
  let x₂ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 2)
  let e₂ : Edge x₀ x₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; rfl)
  let e₀ : Edge x₁ x₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; rfl)
  let e₁ : Edge x₀ x₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; rfl)
  let t : e₂.CompStruct e₀ e₁ :=
    { simplex := SSet.yonedaEquiv σ
      d₂ := (stdSimplex.yonedaEquiv_δ_comp σ (2 : Fin 3)).symm
      d₀ := (stdSimplex.yonedaEquiv_δ_comp σ (0 : Fin 3)).symm
      d₁ := (stdSimplex.yonedaEquiv_δ_comp σ (1 : Fin 3)).symm }
  have hcomp := congrArg (fun m ↦ eHomWhiskerRight H m (eVertex X z)) (eEdge_comp t)
  rw [eHomWhiskerRight_comp] at hcomp
  have hRaw (q : (Δ[1] : SSet.{u}) ⟶ X) {p r : X _⦋0⦌} (eq_e : Edge p r)
      (hp : q.app (op ⦋0⦌) (iv 0) = p) (hr : q.app (op ⦋0⦌) (iv 1) = r)
      (hedge : eq_e.edge = SSet.yonedaEquiv q) :
      eHomWhiskerRight H (eEdge eq_e) (eVertex X z) =
        eqToHom (congrArg (fun o ↦ eVertex X o ⟶[H] eVertex X z) hr.symm) ≫
          eHomWhiskerRight H (eEdge (edgeOfSimplicialMap q)) (eVertex X z) ≫
          eqToHom (congrArg (fun o ↦ eVertex X o ⟶[H] eVertex X z) hp) := by
    subst hp hr
    have : eq_e = edgeOfSimplicialMap q := Edge.ext hedge
    subst this
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h2 := hRaw (stdSimplex.δ (2 : Fin 3) ≫ σ) e₂ rfl rfl rfl
  have h0 := hRaw (stdSimplex.δ (0 : Fin 3) ≫ σ) e₀ rfl rfl rfl
  have h1 := hRaw (stdSimplex.δ (1 : Fin 3) ≫ σ) e₁ rfl rfl rfl
  rw [h2, h0, h1] at hcomp
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hcomp
  have h1raw : eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (stdSimplex.δ (1 : Fin 3) ≫ σ)))
      (ForgetEnrichment.of H (vtx X z)) =
      eHomWhiskerRight H (eEdge (edgeOfSimplicialMap (stdSimplex.δ (1 : Fin 3) ≫ σ))) (eVertex X z) := by
    simp only [eEdge, homotopyEnrichmentEdge_raw, eVertex]
  rw [h1raw, ← hcomp]
  simp only [eqToHom_refl, Category.id_comp]

private theorem isIso_comp_eqToHom_comp {𝒞 : Type*} [Category 𝒞] {A B B' C : 𝒞}
    {f : A ⟶ B} {g : B' ⟶ C} (hBB' : B = B') (hf : IsIso f) (hg : IsIso g) :
    IsIso (f ≫ eqToHom hBB' ≫ g) := by
  subst hBB'
  simp only [eqToHom_refl, Category.id_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ f g hf hg

set_option backward.isDefEq.respectTransparency false in
/-- Two-out-of-three for `IsTruncationEquivalence` on any 2-simplex `σ : Δ[2] ⟶ X`:
if `d₂ σ` and `d₀ σ` are `n`-truncation equivalences, then so is `d₁ σ`. -/
theorem isTruncationEquivalence_d1_of_triangle {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h2 : IsTruncationEquivalence n (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h0 : IsTruncationEquivalence n (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsTruncationEquivalence n (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  intro z hz
  rw [isIso_eHomWhiskerRight_triangle σ z]
  have h0' : IsIso (eHomWhiskerRight H
      (eEdge (edgeOfSimplicialMap (stdSimplex.δ (0 : Fin 3) ≫ σ))) (eVertex X z)) := by
    simpa only [eEdge, homotopyEnrichmentEdge_raw, eVertex] using h0 z hz
  have h2' : IsIso (eHomWhiskerRight H
      (eEdge (edgeOfSimplicialMap (stdSimplex.δ (2 : Fin 3) ≫ σ))) (eVertex X z)) := by
    simpa only [eEdge, homotopyEnrichmentEdge_raw, eVertex] using h2 z hz
  exact isIso_comp_eqToHom_comp _ h0' h2'

set_option backward.isDefEq.respectTransparency false in
/-- Two-out-of-three for `IsTruncationEquivalence` on any 2-simplex `σ : Δ[2] ⟶ X`:
if `d₂ σ` and `d₁ σ` are `n`-truncation equivalences, then so is `d₀ σ`. -/
theorem isTruncationEquivalence_d0_of_triangle {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h2 : IsTruncationEquivalence n (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h1 : IsTruncationEquivalence n (stdSimplex.δ (1 : Fin 3) ≫ σ)) :
    IsTruncationEquivalence n (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
  intro z hz
  have hcomp := (isIso_eHomWhiskerRight_triangle σ z).1 (h1 z hz)
  have h2z : IsIso (eHomWhiskerRight H
      (eEdge (edgeOfSimplicialMap (stdSimplex.δ (2 : Fin 3) ≫ σ))) (eVertex X z)) := by
    simpa only [eEdge, homotopyEnrichmentEdge_raw, eVertex] using h2 z hz
  have h0z : IsIso (eHomWhiskerRight H
      (eEdge (edgeOfSimplicialMap (stdSimplex.δ (0 : Fin 3) ≫ σ))) (eVertex X z)) :=
    IsIso.of_isIso_comp_right
      (eHomWhiskerRight H (eEdge (edgeOfSimplicialMap (stdSimplex.δ (0 : Fin 3) ≫ σ))) (eVertex X z))
      (eqToHom _ ≫ eHomWhiskerRight H
        (eEdge (edgeOfSimplicialMap (stdSimplex.δ (2 : Fin 3) ≫ σ))) (eVertex X z))
  simpa only [eEdge, homotopyEnrichmentEdge_raw, eVertex] using h0z

/-- For `n ≤ k`, the canonical 2-simplex `∞ → k → n` in `N(ℤ_{≥ 0}^∞)^op`. -/
private def postnikovTopNatTriangle {n k : ℕ} (h : n ≤ k) :
    (Δ[2] : SSet.{u}) ⟶ postnikovIndex.{u} :=
  (stdSimplex.opIso.{u} ⦋2⦌).inv ≫
    opFunctor.map (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₂
        (homOfLE (WithTop.coe_le_coe.2 (ULift.up_le.2 h) :
          ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ (ULift.up k : ULift.{u} ℕ)))
        (homOfLE (le_top : ((ULift.up k : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ ⊤)) :
        postnikovNerve.{u} _⦋2⦌))

private theorem postnikovTopNatTriangle_δ {n k : ℕ} (h : n ≤ k) :
    stdSimplex.δ (2 : Fin 3) ≫ postnikovTopNatTriangle.{u} h = postnikovTopToNatEdge.{u} k ∧
    stdSimplex.δ (0 : Fin 3) ≫ postnikovTopNatTriangle.{u} h = postnikovNatToNatEdge.{u} h ∧
    stdSimplex.δ (1 : Fin 3) ≫ postnikovTopNatTriangle.{u} h = postnikovTopToNatEdge.{u} n := by
  let hn' : ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ (ULift.up k : ULift.{u} ℕ) :=
    WithTop.coe_le_coe.2 (ULift.up_le.2 h)
  let τ : (Δ[2] : SSet.{u}) ⟶ postnikovNerve.{u} :=
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₂ (homOfLE hn') (homOfLE (le_top : _ ≤ (⊤ : postnikovPoset.{u}))) :
        postnikovNerve.{u} _⦋2⦌)
  have hδ (i : Fin 3) :
      stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv =
        (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
      ext j; fin_cases i <;> fin_cases j <;> decide
    have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i)
    rw [hrev] at hnat
    exact hnat
  have hface (i : Fin 3) {b a : postnikovPoset.{u}} (hba : b ≤ a)
      (hτ : stdSimplex.δ i.rev ≫ τ = postnikovNerveEdge.{u} hba) :
      stdSimplex.δ i ≫ postnikovTopNatTriangle.{u} h = postnikovIndexEdge.{u} hba := by
    change stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv ≫ opFunctor.map τ =
      (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (postnikovNerveEdge.{u} hba)
    rw [← Category.assoc, hδ i, Category.assoc, ← opFunctor.map_comp, hτ]
  refine ⟨hface 2 le_top ?_, hface 0 hn' ?_, hface 1 le_top ?_⟩
  · apply SSet.yonedaEquiv.injective
    let σ' : postnikovNerve.{u} _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (le_top : ((ULift.up k : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ ⊤))
    change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3).rev ≫ τ) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl
  · apply SSet.yonedaEquiv.injective
    let σ' : postnikovNerve.{u} _⦋1⦌ := ComposableArrows.mk₁ (homOfLE hn')
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3).rev ≫ τ) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl
  · apply SSet.yonedaEquiv.injective
    let σ' : postnikovNerve.{u} _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (le_top : ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ ⊤))
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3).rev ≫ τ) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl

/-- **HTT Remark 5.5.6.27 (highly connected tower)**: a tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X` is
*highly connected* if for every `n : ℕ`, there exists `k : ℕ` such that the leg `F(∞ → k')` induces
an equivalence on `n`-truncations for all `k' ≥ k`. -/
@[expose]
def IsHighlyConnectedTower {X : SSet.{u}} (F : Tower X) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' →
    IsTruncationEquivalence n (postnikovTopToNatEdge.{u} k' ≫ F)

/-- **HTT Remark 5.5.6.27 (highly connected pretower, corrected opposite nerve)** (Hub `#3225`):
a pretower `F : N(ℤ_{≥ 0})^op ⟶ X` is *highly connected* if for every `n : ℕ`, there exists
`k : ℕ` such that the transition `F(k'' → k')` induces an equivalence on `n`-truncations for all
`k'' ≥ k' ≥ k`. -/
@[expose]
def IsHighlyConnectedPretower {X : SSet.{u}} (F : Pretower X) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ ⦃k' k'' : ℕ⦄ (h : k' ≤ k''), k ≤ k' →
    IsTruncationEquivalence n (pretowerIndexEdge.{u} h ≫ F)

/-- **HTT Remark 5.5.6.27 (forward direction for towers)**: every Postnikov tower is highly
connected (with cutoff `k = n`). -/
theorem IsPostnikovTower.isHighlyConnectedTower {X : SSet.{u}} [X.Quasicategory]
    {F : Tower X} (hF : IsPostnikovTower F) : IsHighlyConnectedTower F :=
  fun n ↦ ⟨n, fun k' hk' ↦
    (isTruncationEquivalence_of_isLocalizationMorphism (hF k')).mono hk'⟩

/-- **HTT Remark 5.5.6.27 (forward direction for pretowers)**: every Postnikov pretower is highly
connected (with cutoff `k = n`). -/
theorem IsPostnikovPretower.isHighlyConnectedPretower {X : SSet.{u}} [X.Quasicategory]
    {F : Pretower X} (hF : IsPostnikovPretower F) : IsHighlyConnectedPretower F :=
  fun n ↦ ⟨n, fun _ _ h hk' ↦
    (isTruncationEquivalence_of_isLocalizationMorphism (hF.isLocalizationMorphism_le h)).mono hk'⟩

/-- The underlying pretower of any highly connected tower is highly connected. -/
theorem IsHighlyConnectedTower.isHighlyConnectedPretower_restrict {X : SSet.{u}} [X.Quasicategory]
    {F : Tower X} (hF : IsHighlyConnectedTower F) :
    IsHighlyConnectedPretower (pretowerIndexIncl.{u} ≫ F) := by
  intro n
  obtain ⟨k, hk⟩ := hF n
  refine ⟨k, fun k' k'' h hk' ↦ ?_⟩
  have hfaces := postnikovTopNatTriangle_δ.{u} h
  have h2 : IsTruncationEquivalence n
      (stdSimplex.δ (2 : Fin 3) ≫ postnikovTopNatTriangle.{u} h ≫ F) := by
    rw [← Category.assoc, hfaces.1]
    exact hk k'' (le_trans hk' h)
  have h1 : IsTruncationEquivalence n
      (stdSimplex.δ (1 : Fin 3) ≫ postnikovTopNatTriangle.{u} h ≫ F) := by
    rw [← Category.assoc, hfaces.2.2]
    exact hk k' hk'
  have h0 := isTruncationEquivalence_d0_of_triangle n (postnikovTopNatTriangle.{u} h ≫ F) h2 h1
  rw [← Category.assoc, hfaces.2.1] at h0
  rwa [← Category.assoc, pretowerIndexEdge_comp_incl]

/-- **Corrected converse of HTT Remark 5.5.6.27** (Hub `#3225`, `@Yonoha`): if `F` is a highly
connected tower whose underlying pretower `pretowerIndexIncl ≫ F` is a **Postnikov pretower**,
then `F` is a Postnikov tower.

The printed text of HTT Remark 5.5.6.27 erroneously weakens the second hypothesis to "underlying
pretower is highly connected"; `not_isPostnikovTower_collapseBoolTower` refutes that printed
converse in `spaces.{u}`. -/
theorem isPostnikovTower_of_isHighlyConnectedTower_of_isPostnikovPretower
    {X : SSet.{u}} [X.Quasicategory] {F : Tower X}
    (hHC : IsHighlyConnectedTower F)
    (hPre : IsPostnikovPretower (pretowerIndexIncl.{u} ≫ F)) :
    IsPostnikovTower F := by
  intro n
  obtain ⟨k₀, hk₀⟩ := hHC n
  let k : ℕ := max k₀ n
  have hnk : n ≤ k := le_max_right k₀ n
  have hk₀k : k₀ ≤ k := le_max_left k₀ n
  have hfaces := postnikovTopNatTriangle_δ.{u} hnk
  have hTopK : IsTruncationEquivalence n (postnikovTopToNatEdge.{u} k ≫ F) := hk₀ k hk₀k
  have hKN : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X)
      (postnikovNatToNatEdge.{u} hnk ≫ F) := by
    have hloc := hPre.isLocalizationMorphism_le hnk
    rwa [← Category.assoc, pretowerIndexEdge_comp_incl] at hloc
  rw [isLocalizationMorphism_truncated_iff]
  refine ⟨?_, ?_⟩
  · have htr := ((isLocalizationMorphism_truncated_iff n _).1 hKN).1
    have hEq : (postnikovTopToNatEdge.{u} n ≫ F).app (op ⦋0⦌) (iv 1) =
        (postnikovNatToNatEdge.{u} hnk ≫ F).app (op ⦋0⦌) (iv 1) := by
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
        postnikovTopToNatEdge, postnikovNatToNatEdge, postnikovIndexEdge_one]
    rwa [hEq]
  · have htri := isTruncationEquivalence_d1_of_triangle n (postnikovTopNatTriangle.{u} hnk ≫ F)
      (by rw [← Category.assoc, hfaces.1]; exact hTopK)
      (by rw [← Category.assoc, hfaces.2.1]
          exact isTruncationEquivalence_of_isLocalizationMorphism hKN)
    rwa [← Category.assoc, hfaces.2.2] at htri

/-- **Criterion `(*)` of HTT Remark 5.5.6.27** (with the opposite nerve `N(ℤ_{≥ 0}^∞)^op`
corrected as in Hub `#3225#issuecomment-7940480224`): every limit tower in `X` whose underlying
pretower is highly connected is itself highly connected. -/
@[expose]
def SatisfiesHighlyConnectedLimitCriterion (X : SSet.{u}) : Prop :=
  ∀ F : Tower X, IsLimitTower F →
    IsHighlyConnectedPretower (pretowerIndexIncl.{u} ≫ F) → IsHighlyConnectedTower F

/-- **HTT Remark 5.5.6.27 (reduction of Proposition 5.5.6.26 `(2) ⇒ (1)` to criterion `(*)`)**:
criterion `(*)` implies that every limit tower whose underlying pretower is a Postnikov pretower is
a Postnikov tower. -/
theorem SatisfiesHighlyConnectedLimitCriterion.isPostnikovTower_of_isLimitTower_of_isPostnikovPretower
    {X : SSet.{u}} [X.Quasicategory] (hStar : SatisfiesHighlyConnectedLimitCriterion X)
    {F : Tower X} (hLim : IsLimitTower F)
    (hPre : IsPostnikovPretower (pretowerIndexIncl.{u} ≫ F)) :
    IsPostnikovTower F :=
  isPostnikovTower_of_isHighlyConnectedTower_of_isPostnikovPretower
    (hStar F hLim hPre.isHighlyConnectedPretower) hPre

end

end HigherToposTheory.PostnikovTowers

/-! ### Part 2: Discrete 0-truncated `Bool` counterexample to the printed Remark 5.5.6.27 converse -/

namespace HigherToposTheory.PostnikovTowers

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- Ordinary contravariant diagram `ℤ_{≥ 0}^∞,op ⥤ Type u` sending every stage (including `0` and
`∞`) to `ULift Bool`, every nonidentity arrow into stage `0` to `const (ULift.up true)`, and every
other arrow to `id`. Adapted from `@Yonoha`'s 0-truncated counterexample on Hub `#3225`
(`#3225#issuecomment-7940480224`). -/
@[expose]
def collapseBoolPosetFunctor : (postnikovPoset.{u + 1})ᵒᵖ ⥤ Type u where
  obj _ := ULift.{u} Bool
  map {x y} _ :=
    if y.unop = x.unop then 𝟙 (ULift.{u} Bool)
    else if y.unop = ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) then
      TypeCat.ofHom fun _ : ULift.{u} Bool ↦ ULift.up true
    else 𝟙 (ULift.{u} Bool)
  map_id _ := by simp
  map_comp {x y z} f g := by
    have hzy : z.unop ≤ y.unop := leOfHom g.unop
    have hyx : y.unop ≤ x.unop := leOfHom f.unop
    by_cases hzxEq : z.unop = x.unop
    · have hyxEq : y.unop = x.unop := le_antisymm hyx (hzxEq ▸ hzy)
      have hzyEq : z.unop = y.unop := hzxEq.trans hyxEq.symm
      rw [ite_eq_left hzxEq, ite_eq_left hyxEq, ite_eq_left hzyEq, Category.id_comp]
    · by_cases hz0 : z.unop = ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1})
      · by_cases hzyEq : z.unop = y.unop
        · have hy0 : y.unop = ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) :=
            hzyEq ▸ hz0
          have hyxNe : y.unop ≠ x.unop := fun h ↦ hzxEq (hzyEq.trans h)
          rw [ite_eq_right hzxEq, ite_eq_left hz0, ite_eq_right hyxNe, ite_eq_left hy0,
            ite_eq_left hzyEq, Category.comp_id]
        · rw [ite_eq_right hzxEq, ite_eq_left hz0, ite_eq_right hzyEq]
          ext b
          rfl
      · have hy0 : y.unop ≠ ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) := by
          intro hy0
          have hyLe : y.unop ≤ z.unop := by
            rw [hy0]
            cases hz : z.unop with
            | none => exact le_top
            | some m => exact WithTop.coe_le_coe.2 (ULift.up_le.2 (Nat.zero_le m.down))
          exact hz0 ((le_antisymm hzy hyLe).trans hy0)
        rw [ite_eq_right hzxEq, ite_eq_right hz0, ite_eq_right hy0, ite_self, ite_self,
          Category.id_comp]

/-- Swap-repaired companion diagram `ℤ_{≥ 0}^∞,op ⥤ Type u` on the exact same `ULift Bool` objects,
replacing ONLY the nonidentity maps into stage `0` by the swap `Bool.not`. Adapted from `@Yonoha`
on Hub `#3225` (`#3225#issuecomment-7940480224`). -/
@[expose]
def swapBoolPosetFunctor : (postnikovPoset.{u + 1})ᵒᵖ ⥤ Type u where
  obj _ := ULift.{u} Bool
  map {x y} _ :=
    if y.unop = x.unop then 𝟙 (ULift.{u} Bool)
    else if y.unop = ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) then
      TypeCat.ofHom fun b : ULift.{u} Bool ↦ ULift.up (!b.down)
    else 𝟙 (ULift.{u} Bool)
  map_id _ := by simp
  map_comp {x y z} f g := by
    have hzy : z.unop ≤ y.unop := leOfHom g.unop
    have hyx : y.unop ≤ x.unop := leOfHom f.unop
    by_cases hzxEq : z.unop = x.unop
    · have hyxEq : y.unop = x.unop := le_antisymm hyx (hzxEq ▸ hzy)
      have hzyEq : z.unop = y.unop := hzxEq.trans hyxEq.symm
      rw [ite_eq_left hzxEq, ite_eq_left hyxEq, ite_eq_left hzyEq, Category.id_comp]
    · by_cases hz0 : z.unop = ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1})
      · by_cases hzyEq : z.unop = y.unop
        · have hy0 : y.unop = ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) :=
            hzyEq ▸ hz0
          have hyxNe : y.unop ≠ x.unop := fun h ↦ hzxEq (hzyEq.trans h)
          rw [ite_eq_right hzxEq, ite_eq_left hz0, ite_eq_right hyxNe, ite_eq_left hy0,
            ite_eq_left hzyEq, Category.comp_id]
        · have hy0 : y.unop ≠ ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) := by
            intro hy0
            exact hzyEq (hz0.trans hy0.symm)
          rw [ite_eq_right hzxEq, ite_eq_left hz0, ite_eq_right hzyEq, ite_eq_right hy0,
            ite_self, Category.id_comp]
      · have hy0 : y.unop ≠ ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) := by
          intro hy0
          have hyLe : y.unop ≤ z.unop := by
            rw [hy0]
            cases hz : z.unop with
            | none => exact le_top
            | some m => exact WithTop.coe_le_coe.2 (ULift.up_le.2 (Nat.zero_le m.down))
          exact hz0 ((le_antisymm hzy hyLe).trans hy0)
        rw [ite_eq_right hzxEq, ite_eq_right hz0, ite_eq_right hy0, ite_self, ite_self,
          Category.id_comp]

/-- Turn any ordinary contravariant diagram `G : (postnikovPoset.{u + 1})ᵒᵖ ⥤ Type u` into a
simplicial map `postnikovIndex.{u + 1} ⟶ nerve (Type u)` without universe-level friction between
`Preorder` (`Category.{u + 1}`) and `Type u` (`Category.{u}`). -/
@[expose]
def posetFunctorToNerveType (G : (postnikovPoset.{u + 1})ᵒᵖ ⥤ Type u) :
    postnikovIndex.{u + 1} ⟶ nerve (Type u) where
  app d := TypeCat.ofHom fun x ↦
    ((nerveOpIso postnikovPoset.{u + 1}).inv.app d x : ComposableArrows postnikovPoset.{u + 1}ᵒᵖ d.unop.len) ⋙ G
  naturality _ d' f := by
    ext x
    have hnat : ((nerveOpIso postnikovPoset.{u + 1}).inv.app d' (postnikovIndex.map f x) :
        ComposableArrows postnikovPoset.{u + 1}ᵒᵖ d'.unop.len) =
        (SimplexCategory.toCat.map f.unop).toFunctor ⋙
          ((nerveOpIso postnikovPoset.{u + 1}).inv.app _ x) :=
      ConcreteCategory.congr_hom ((nerveOpIso postnikovPoset.{u + 1}).inv.naturality f) x
    exact congrArg (fun c : ComposableArrows postnikovPoset.{u + 1}ᵒᵖ d'.unop.len ↦ c ⋙ G) hnat

/-- The discrete 0-truncated `Bool`-valued counterexample tower in `spaces.{u}` refuting the
printed converse of HTT Remark 5.5.6.27 (`#3225`, `#3225#issuecomment-7940480224`). -/
@[expose]
def collapseBoolTower : Tower spaces.{u} :=
  posetFunctorToNerveType collapseBoolPosetFunctor.{u} ≫ discreteSpaces.{u}

/-- The swap-repaired discrete `Bool`-valued Postnikov tower in `spaces.{u}` having the exact
same stage objects as `collapseBoolTower` (`#3225`, `#3225#issuecomment-7940480224`). -/
@[expose]
def swapBoolTower : Tower spaces.{u} :=
  posetFunctorToNerveType swapBoolPosetFunctor.{u} ≫ discreteSpaces.{u}

set_option backward.isDefEq.respectTransparency false in
/-- Helper: evaluate a tower built from a functor `G : postnikovPosetᵒᵖ ⥤ Type u` via
`discreteSpaces` on any edge `postnikovIndexEdge h`. -/
private theorem discretePosetTower_edge (G : (postnikovPoset.{u + 1})ᵒᵖ ⥤ Type u)
    {b a : postnikovPoset.{u + 1}} (h : b ≤ a) :
    postnikovIndexEdge.{u + 1} h ≫ posetFunctorToNerveType G ≫ discreteSpaces.{u} =
      SSet.yonedaEquiv.symm
        (spacesEdgeOfHom (discreteKanFunctor.map (G.map (homOfLE h).op))).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hnerve : SSet.yonedaEquiv (postnikovIndexEdge.{u + 1} h) =
      SSet.opObjEquiv.symm (ComposableArrows.mk₁ (homOfLE h) : postnikovNerve.{u + 1} _⦋1⦌) := by
    apply SSet.opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin
    funext k
    have h0 := postnikovIndexEdge_app_zero h 0
    have h1 := postnikovIndexEdge_app_zero h 1
    simp only [↓reduceIte, one_ne_zero] at h0 h1
    fin_cases k
    · change (SSet.opObjEquiv (SSet.yonedaEquiv (postnikovIndexEdge.{u + 1} h))).obj 0 = b
      have hv : (SSet.opObjEquiv (SSet.yonedaEquiv (postnikovIndexEdge.{u + 1} h))).obj 0 =
          postnikovIndexVertex ((postnikovIndexEdge.{u + 1} h).app (op ⦋0⦌) (iv 1)) := by
        have hδ := stdSimplex.yonedaEquiv_δ_comp (postnikovIndexEdge.{u + 1} h) (0 : Fin 2)
        rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hδ
        unfold postnikovIndexVertex
        rw [hδ]
        rfl
      rw [hv, h1]
    · change (SSet.opObjEquiv (SSet.yonedaEquiv (postnikovIndexEdge.{u + 1} h))).obj 1 = a
      have hv : (SSet.opObjEquiv (SSet.yonedaEquiv (postnikovIndexEdge.{u + 1} h))).obj 1 =
          postnikovIndexVertex ((postnikovIndexEdge.{u + 1} h).app (op ⦋0⦌) (iv 0)) := by
        have hδ := stdSimplex.yonedaEquiv_δ_comp (postnikovIndexEdge.{u + 1} h) (1 : Fin 2)
        rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hδ
        unfold postnikovIndexVertex
        rw [hδ]
        rfl
      rw [hv, h0]
  have hInv : ((nerveOpIso postnikovPoset.{u + 1}).inv.app (op ⦋1⦌)
      (SSet.yonedaEquiv (postnikovIndexEdge.{u + 1} h)) :
      ComposableArrows postnikovPoset.{u + 1}ᵒᵖ 1) =
      ComposableArrows.mk₁ (homOfLE h).op := by
    rw [hnerve, nerveOpIso_inv_app]
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have hStep : (posetFunctorToNerveType G).app (op ⦋1⦌)
      (SSet.yonedaEquiv (postnikovIndexEdge.{u + 1} h)) =
      ComposableArrows.mk₁ (G.map (homOfLE h).op) := by
    change (((nerveOpIso postnikovPoset.{u + 1}).inv.app (op ⦋1⦌)
        (SSet.yonedaEquiv (postnikovIndexEdge.{u + 1} h)) :
        ComposableArrows postnikovPoset.{u + 1}ᵒᵖ 1)) ⋙ G = _
    rw [hInv]
    exact ComposableArrows.ext₁ rfl rfl (by simp)
  rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hStep, discreteSpaces_app]
  exact congrArg ordinaryChainSimplex (ComposableArrows.ext₁ rfl rfl rfl)

/-- Every stage vertex of `collapseBoolTower` is the discrete 2-point space
`discreteKan (ULift Bool)`. -/
theorem collapseBoolTower_obj (v : postnikovIndex.{u + 1} _⦋0⦌) :
    collapseBoolTower.{u}.app (op ⦋0⦌) v = spaces.ofKan (discreteKan (ULift.{u} Bool)) := by
  have h0 : (posetFunctorToNerveType collapseBoolPosetFunctor.{u}).app (op ⦋0⦌) v =
      nerveEquiv.symm (ULift.{u} Bool) := by
    apply nerveEquiv.injective
    rfl
  change discreteSpaces.{u}.app (op ⦋0⦌)
      ((posetFunctorToNerveType collapseBoolPosetFunctor.{u}).app (op ⦋0⦌) v) = _
  rw [h0]
  exact discreteSpaces_vertex (ULift.{u} Bool)

/-- Every stage vertex of `swapBoolTower` is the identical discrete 2-point space
`discreteKan (ULift Bool)`. -/
theorem swapBoolTower_obj (v : postnikovIndex.{u + 1} _⦋0⦌) :
    swapBoolTower.{u}.app (op ⦋0⦌) v = spaces.ofKan (discreteKan (ULift.{u} Bool)) := by
  have h0 : (posetFunctorToNerveType swapBoolPosetFunctor.{u}).app (op ⦋0⦌) v =
      nerveEquiv.symm (ULift.{u} Bool) := by
    apply nerveEquiv.injective
    rfl
  change discreteSpaces.{u}.app (op ⦋0⦌)
      ((posetFunctorToNerveType swapBoolPosetFunctor.{u}).app (op ⦋0⦌) v) = _
  rw [h0]
  exact discreteSpaces_vertex (ULift.{u} Bool)

/-- Every stage of `collapseBoolTower` is `0`-truncated (hence `n`-truncated for all `n : ℕ`). -/
theorem isTruncatedObject_collapseBoolTower (v : postnikovIndex.{u + 1} _⦋0⦌) :
    IsTruncatedObject 0 (collapseBoolTower.{u}.app (op ⦋0⦌) v) := by
  rw [collapseBoolTower_obj]
  exact isDiscreteObject_spaces_discreteKan (ULift.{u} Bool)

/-- Helper: an edge of `spaces.{u}` induced by a bijection `f : A ⟶ B` in `Type u` is an
equivalence edge. -/
private theorem isEquivalenceEdge_discreteMap {A B : Type u} (f : A ⟶ B)
    (hf : IsIso f) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (spacesEdgeOfHom (discreteKanFunctor.map f)).edge) := by
  unfold IsEquivalenceEdge
  rw [Equiv.apply_symm_apply]
  have step : ∀ {x y : spaces.{u} _⦋0⦌} (e : Edge x y), IsIso (homMk e) →
      IsIso (homMk (Edge.mk' e.edge)) := by
    intro x y e he
    rcases e with ⟨edge, hsrc, htgt⟩
    subst hsrc htgt
    exact he
  apply step (spacesEdgeOfHom (discreteKanFunctor.map f))
  have : IsIso (discreteKanFunctor.map f) := Functor.map_isIso discreteKanFunctor f
  have hWE : simplicialGeometricWeakEquivalences (discreteKanFunctor.map f).hom := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    change IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (discreteKanFunctor.map f).hom)
    infer_instance
  exact isIso_homMk_spacesEdgeOfHom_of_weakEquivalence (discreteKanFunctor.map f) hWE

/-- On all edges with target stage `≥ 1`, `collapseBoolTower` acts by the identity, hence by an
equivalence edge. -/
theorem isEquivalenceEdge_collapseBoolTower_of_one_le {b a : postnikovPoset.{u + 1}} (h : b ≤ a)
    (hb : ((ULift.up 1 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) ≤ b) :
    IsEquivalenceEdge (postnikovIndexEdge.{u + 1} h ≫ collapseBoolTower.{u}) := by
  rw [collapseBoolTower, discretePosetTower_edge]
  have hb0 : b ≠ ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) := by
    intro h0
    rw [h0] at hb
    have h10 : (1 : ℕ) ≤ 0 := ULift.up_le.1 (WithTop.coe_le_coe.1 hb)
    omega
  have hmap : collapseBoolPosetFunctor.{u}.map (homOfLE h).op = 𝟙 (ULift.{u} Bool) := by
    dsimp only [collapseBoolPosetFunctor]
    rw [ite_eq_right hb0, ite_self]
  rw [hmap]
  exact isEquivalenceEdge_discreteMap (𝟙 _) inferInstance

/-- `collapseBoolTower` is a genuine ∞-categorical limit tower in `spaces.{u}`. -/
theorem isLimitTower_collapseBoolTower : IsLimitTower collapseBoolTower.{u} := by
  unfold IsLimitTower towerCone
  exact isLimitDiagram_towerConeChart_of_isEquivalenceEdge collapseBoolTower.{u} 1
    (fun h hb ↦ isEquivalenceEdge_collapseBoolTower_of_one_le h hb)

/-- `collapseBoolTower` is a highly connected tower (cutoff `k = 1` for every `n : ℕ`). -/
theorem isHighlyConnectedTower_collapseBoolTower :
    IsHighlyConnectedTower collapseBoolTower.{u} := by
  intro n
  refine ⟨1, fun k' hk' ↦ ?_⟩
  exact isTruncationEquivalence_of_isEquivalenceEdge n
    (isEquivalenceEdge_collapseBoolTower_of_one_le le_top
      (WithTop.coe_le_coe.2 (ULift.up_le.2 hk')))

/-- The underlying pretower of `collapseBoolTower` is highly connected (cutoff `k = 1` for every
`n : ℕ`). -/
theorem isHighlyConnectedPretower_collapseBoolTower :
    IsHighlyConnectedPretower (pretowerIndexIncl.{u + 1} ≫ collapseBoolTower.{u}) :=
  isHighlyConnectedTower_collapseBoolTower.isHighlyConnectedPretower_restrict

/-- **Refutation of the printed converse of HTT Remark 5.5.6.27** (Hub `#3225`, `@Yonoha`):
`collapseBoolTower` is a limit tower in `spaces.{u}` that is highly connected, has a highly
connected underlying pretower, and has `0`-truncated stages, yet is NOT a Postnikov tower because
its apex-to-stage-`0` leg collapses `Bool` to `true`. -/
theorem not_isPostnikovTower_collapseBoolTower :
    ¬ IsPostnikovTower collapseBoolTower.{u} := by
  intro hPost
  have h0 := hPost 0
  let cTrue : ULift.{u} Bool ⟶ ULift.{u} Bool :=
    TypeCat.ofHom fun _ : ULift.{u} Bool ↦ ULift.up true
  have hedge : postnikovTopToNatEdge.{u + 1} 0 ≫ collapseBoolTower.{u} =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (discreteKanFunctor.map cTrue)).edge := by
    unfold postnikovTopToNatEdge collapseBoolTower
    rw [discretePosetTower_edge]
    have hmap : collapseBoolPosetFunctor.{u}.map
        (homOfLE (le_top : ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) ≤ ⊤)).op =
        cTrue := by
      have hne : ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) ≠ ⊤ :=
        WithTop.coe_ne_top
      dsimp only [collapseBoolPosetFunctor]
      rw [ite_eq_right hne, ite_eq_left rfl]
    rw [hmap]
    rfl
  rw [hedge] at h0
  have htr : truncatedObjectProperty (0 : ℤ) spaces.{u}
      (HomotopyCategory.mk (spaces.ofKan (discreteKan (ULift.{u} Bool)))) :=
    isDiscreteObject_spaces_discreteKan (ULift.{u} Bool)
  let e := spacesEdgeOfHom (discreteKanFunctor.map cTrue)
  let eId := spacesEdgeOfHom (discreteKanFunctor.map (𝟙 (ULift.{u} Bool)))
  have hcompEq : homMk e ≫ homMk eId = homMk e ≫ homMk e := by
    apply (bijective_spacesπ₀_map (A := ULift.{u} Bool) rfl).1
    funext c
    change (spacesπ₀.map (homMk e ≫ homMk eId)) c = (spacesπ₀.map (homMk e ≫ homMk e)) c
    rw [Functor.map_comp, Functor.map_comp]
    change spacesπ₀.map (homMk eId) (spacesπ₀.map (homMk e) c) =
      spacesπ₀.map (homMk e) (spacesπ₀.map (homMk e) c)
    rw [spacesπ₀_map_homMk, spacesπ₀_map_homMk, spacesπ₀_map_homMk,
      spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom]
    induction c with | _ x => rfl
  have hEq : homMk eId = homMk e := (h0.bijective_homMk_comp htr).1 hcompEq
  have hπ := congrFun (mapπ₀_spacesHom_eq_of_homMk_eq hEq)
    (π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) (ULift.up false))
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hπ
  have hval := congrArg (π₀DiscreteKanEquiv (ULift.{u} Bool)) hπ
  exact Bool.false_ne_true (congrArg ULift.down hval)

/-- Replacing only the arrows into stage `0` by the swap `Bool.not` yields a genuine Postnikov
tower on the exact same stage objects (`#3225`, `#3225#issuecomment-7940480224`). -/
theorem isPostnikovTower_swapBoolTower : IsPostnikovTower swapBoolTower.{u} := by
  intro n
  rw [isLocalizationMorphism_truncated_iff]
  refine ⟨?_, ?_⟩
  · have hobj : (postnikovTopToNatEdge.{u + 1} n ≫ swapBoolTower.{u}).app (op ⦋0⦌) (iv 1) =
        spaces.ofKan (discreteKan (ULift.{u} Bool)) := by
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, swapBoolTower_obj]
    rw [hobj]
    exact IsTruncatedObject.mono (Int.natCast_nonneg n)
      (isDiscreteObject_spaces_discreteKan (ULift.{u} Bool))
  · refine isTruncationEquivalence_of_isEquivalenceEdge n ?_
    unfold postnikovTopToNatEdge swapBoolTower
    rw [discretePosetTower_edge]
    cases n with
    | zero =>
      let swapMap : ULift.{u} Bool ⟶ ULift.{u} Bool :=
        TypeCat.ofHom fun b : ULift.{u} Bool ↦ ULift.up (!b.down)
      have hmap : swapBoolPosetFunctor.{u}.map
          (homOfLE (le_top : ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) ≤ ⊤)).op =
          swapMap := by
        have hne : ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) ≠ ⊤ :=
          WithTop.coe_ne_top
        dsimp only [swapBoolPosetFunctor]
        rw [ite_eq_right hne, ite_eq_left rfl]
      rw [hmap]
      have : IsIso swapMap :=
        ⟨⟨swapMap,
          by ext b; cases b with | up x => cases x <;> rfl,
          by ext b; cases b with | up x => cases x <;> rfl⟩⟩
      exact isEquivalenceEdge_discreteMap swapMap inferInstance
    | succ m =>
      have hmap : swapBoolPosetFunctor.{u}.map
          (homOfLE (le_top :
            ((ULift.up (m + 1) : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) ≤ ⊤)).op =
          𝟙 (ULift.{u} Bool) := by
        have hne : ((ULift.up (m + 1) : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) ≠ ⊤ :=
          WithTop.coe_ne_top
        have h0 : ((ULift.up (m + 1) : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) ≠
            ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) := by
          intro h
          have : m + 1 = 0 := ULift.up.inj (WithTop.coe_injective h)
          omega
        dsimp only [swapBoolPosetFunctor]
        rw [ite_eq_right hne, ite_eq_right h0]
      rw [hmap]
      exact isEquivalenceEdge_discreteMap (𝟙 _) inferInstance

/-- `swapBoolTower` is also a limit tower in `spaces.{u}`. -/
theorem isLimitTower_swapBoolTower : IsLimitTower swapBoolTower.{u} := by
  unfold IsLimitTower towerCone
  refine isLimitDiagram_towerConeChart_of_isEquivalenceEdge swapBoolTower.{u} 1 (fun {b a} h hb ↦ ?_)
  rw [swapBoolTower, discretePosetTower_edge]
  have hb0 : b ≠ ((ULift.up 0 : ULift.{u + 1} ℕ) : postnikovPoset.{u + 1}) := by
    intro h0
    rw [h0] at hb
    have h10 : (1 : ℕ) ≤ 0 := ULift.up_le.1 (WithTop.coe_le_coe.1 hb)
    omega
  have hmap : swapBoolPosetFunctor.{u}.map (homOfLE h).op = 𝟙 (ULift.{u} Bool) := by
    dsimp only [swapBoolPosetFunctor]
    rw [ite_eq_right hb0, ite_self]
  rw [hmap]
  exact isEquivalenceEdge_discreteMap (𝟙 _) inferInstance

end

end HigherToposTheory.PostnikovTowers

/-! ### Part 3: Ordinary inverse-tower & cofinal-tail RLP lifting (`@Yonoha`, `#3225`) -/

namespace HigherToposTheory.InverseNatConnectivity

section

variable {C : Type u} [Category.{v} C]

/-- **Ordinary inverse-tower projection lifting** (adapted from `@Yonoha`,
`#3225#issuecomment-8042909569`): for any inverse `ℕ`-tower `F : ℕᵒᵖ ⥤ C` and any supplied
limiting cone `c : Cone F`, if every adjacent transition `F(j + 1) ⟶ F(j)` has the right lifting
property against `i`, then the original projection `c.pt ⟶ F(0)` also has RLP against `i`. -/
theorem inverseNatTower_projection_hasLiftingProperty
    {A B : C} (i : A ⟶ B) (F : ℕᵒᵖ ⥤ C) (c : Cone F)
    (hc : IsLimit c)
    (hF : ∀ j : ℕ, HasLiftingProperty i (F.map (homOfLE (Order.le_succ j)).op)) :
    HasLiftingProperty i (c.π.app (Opposite.op (0 : ℕ))) := by
  apply HasLiftingProperty.iff_op.2
  change HasLiftingProperty ((coconeRightOpOfCone c).ι.app (⊥ : ℕ)) i.op
  refine HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot
    (hc := isColimitCoconeRightOpOfCone F hc) (p := i.op) ?_
  intro j _
  change HasLiftingProperty (F.map (homOfLE (Order.le_succ j)).op).op i.op
  exact (hF j).op

/-- Shift functor `j ↦ k + j` on `ℕ` (adapted from `@Yonoha`, `#3225#issuecomment-8043445196`). -/
@[expose]
def inverseNatTail (k : ℕ) : ℕ ⥤ ℕ :=
  (show Monotone (fun j : ℕ ↦ k + j) from by
    intro a b h
    change k + a ≤ k + b
    omega).functor

/-- Left adjoint `j ↦ j - k` to `inverseNatTail k` (adapted from `@Yonoha`,
`#3225#issuecomment-8043445196`). -/
@[expose]
def inverseNatTailLeft (k : ℕ) : ℕ ⥤ ℕ :=
  (show Monotone (fun j : ℕ ↦ j - k) from by
    intro a b h
    change a - k ≤ b - k
    omega).functor

/-- `inverseNatTail k` is a right adjoint, hence its opposite is initial for limits (adapted from
`@Yonoha`, `#3225#issuecomment-8043445196`). -/
instance inverseNatTail_rightAdjoint (k : ℕ) :
    (inverseNatTail k).IsRightAdjoint where
  exists_leftAdjoint := ⟨inverseNatTailLeft k, ⟨
    Adjunction.mkOfUnitCounit {
      unit := {
        app := fun j ↦ homOfLE (show j ≤ k + (j - k) by omega)
        naturality := by intros; apply Subsingleton.elim }
      counit := {
        app := fun j ↦ homOfLE (show k + j - k ≤ j by omega)
        naturality := by intros; apply Subsingleton.elim }
      left_triangle := by ext j; apply Subsingleton.elim
      right_triangle := by ext j; apply Subsingleton.elim
    }⟩⟩

/-- Whiskering a supplied limiting cone on `F : ℕᵒᵖ ⥤ C` along `(inverseNatTail k).op` preserves
its limit property (adapted from `@Yonoha`, `#3225#issuecomment-8043445196`). -/
noncomputable def inverseNatTail_isLimit (k : ℕ) (F : ℕᵒᵖ ⥤ C)
    (c : Cone F) (hc : IsLimit c) :
    IsLimit (c.whisker (inverseNatTail k).op) :=
  (Functor.Initial.isLimitWhiskerEquiv (inverseNatTail k).op c).symm hc

/-- The tail-zero leg of the whiskered cone is definitionally the original leg `c.π.app (op k)`
(adapted from `@Yonoha`, `#3225#issuecomment-8043445196`). -/
theorem inverseNatTail_first_leg (k : ℕ) (F : ℕᵒᵖ ⥤ C)
    (c : Cone F) :
    (c.whisker (inverseNatTail k).op).π.app (op (0 : ℕ)) =
      c.π.app (op k) := rfl

/-- **Cofinal-tail projection lifting** (adapted from `@Yonoha`, `#3225#issuecomment-8043445196`):
if every adjacent transition `F(k + j + 1) ⟶ F(k + j)` from cutoff `k` onward has RLP against `i`,
then the original projection `c.π.app (op k)` has RLP against `i`. -/
theorem inverseNatTower_tailProjection_hasLiftingProperty
    {A B : C} (i : A ⟶ B) (F : ℕᵒᵖ ⥤ C) (c : Cone F)
    (hc : IsLimit c) (k : ℕ)
    (hF : ∀ j : ℕ, HasLiftingProperty i
      (F.map (homOfLE (Order.le_succ (k + j))).op)) :
    HasLiftingProperty i (c.π.app (op k)) := by
  let G := (inverseNatTail k).op ⋙ F
  have hh : ∀ j : ℕ, HasLiftingProperty i
      (G.map (homOfLE (Order.le_succ j)).op) := by
    intro j
    change HasLiftingProperty i
      (F.map ((inverseNatTail k).map (homOfLE (Order.le_succ j))).op)
    have h : (inverseNatTail k).map (homOfLE (Order.le_succ j)) =
        homOfLE (Order.le_succ (k + j)) := Subsingleton.elim _ _
    rw [h]
    exact hF j
  change HasLiftingProperty i ((c.whisker (inverseNatTail k).op).π.app (op (0 : ℕ)))
  exact inverseNatTower_projection_hasLiftingProperty i G
    (c.whisker (inverseNatTail k).op) (inverseNatTail_isLimit k F c hc) hh

end

end HigherToposTheory.InverseNatConnectivity

/-! ### Part 4: Finite-degree truncation-square ↔ connectivity & boundary RLP (`@Yonoha`, `#3225`) -/

namespace HigherToposTheory

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- Given a commutative truncation comparison square `homMk ta ≫ homMk e = homMk f ≫ homMk tb`
with `(m + 1)`-connective units `ta, tb` and invertible comparison `e`, the morphism `f` is
`m`-connective (adapted from `@Yonoha`, `#3225#issuecomment-8043570301`). -/
theorem isNConnective_of_iso_truncationSquare
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {a b A B : X _⦋0⦌} (f : Edge a b)
    (ta : Edge a A) (tb : Edge b B) (e : Edge A B)
    (sq : homMk ta ≫ homMk e = homMk f ≫ homMk tb)
    (he : IsIso (homMk e))
    (ha : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) ta)
    (hb : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) tb) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f := by
  obtain ⟨q, hq⟩ := exists_edge_of_homotopyCategory_hom (homMk ta ≫ homMk e)
  have hcomp := hX.connectivityAmbient.isNConnective_comp hq.symm ha
    (isNConnective_of_isIso e he _)
  exact hX.connectivityAmbient.isNConnective_of_comp_of_succ
    (sq.symm.trans hq.symm) hb
    (hcomp.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.le_succ m))))

/-- In an ∞-topos, any `m`-truncation localization morphism (`m : ℕ`) is `(m + 1)`-connective
(wrapper around `IsInfinityTopos.isNConnective_succ_of_isLocalizationMorphism`; adapted from
`@Yonoha`, `#3225#issuecomment-8043570301`). -/
theorem finite_truncation_unit_isNConnective
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {a A : X _⦋0⦌} (ta : Edge a A)
    (ha : IsLocalizationMorphism (truncatedObjectProperty (m : ℤ) X)
      (SSet.yonedaEquiv.symm ta.edge)) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) ta :=
  hX.isNConnective_succ_of_isLocalizationMorphism m ha

/-- A Kan fibration `p : Y ⟶ Z` admitting an invertible `m`-truncation comparison square in
`spaces.{u}` has the strict right lifting property against every boundary inclusion
`∂Δ^k ↪ Δ^k` for `k ≤ m` (adapted from `@Yonoha`, `#3225#issuecomment-8043570301`). -/
theorem hasLiftingProperty_boundary_of_iso_truncationSquare
    (hX : IsInfinityTopos.{u, u + 1} spaces.{u}) (m : ℕ)
    {Y Z : KanCat.{u}} (p : Y ⟶ Z)
    [HomotopicalAlgebra.Fibration p.hom]
    {A B : spaces.{u} _⦋0⦌}
    (ta : Edge (spaces.ofKan Y) A) (tb : Edge (spaces.ofKan Z) B) (e : Edge A B)
    (sq : homMk ta ≫ homMk e = homMk (spacesEdgeOfHom p) ≫ homMk tb)
    (he : IsIso (homMk e))
    (ha : IsLocalizationMorphism (truncatedObjectProperty (m : ℤ) spaces.{u})
      (SSet.yonedaEquiv.symm ta.edge))
    (hb : IsLocalizationMorphism (truncatedObjectProperty (m : ℤ) spaces.{u})
      (SSet.yonedaEquiv.symm tb.edge))
    (k : ℕ) (hk : k ≤ m) :
    HasLiftingProperty (SSet.boundary.{u} k).ι p.hom :=
  (isNConnective_spacesEdgeOfHom_iff p _).1
    (isNConnective_of_iso_truncationSquare hX m (spacesEdgeOfHom p)
      ta tb e sq he (finite_truncation_unit_isNConnective hX m ta ha)
      (finite_truncation_unit_isNConnective hX m tb hb))
    k (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hk))

/-- Conversely, in an ∞-topos, any `(n + 1)`-connective morphism `f` makes every supplied
`n`-truncation comparison square invertible (adapted from `@Yonoha`,
`#3225#issuecomment-8043570301`). -/
theorem isIso_truncationSquare_of_isNConnective
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {a b A B : X _⦋0⦌} (f : Edge a b)
    (ta : Edge a A) (tb : Edge b B) (e : Edge A B)
    (sq : homMk ta ≫ homMk e = homMk f ≫ homMk tb)
    (ha : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X)
      (SSet.yonedaEquiv.symm ta.edge))
    (hb : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X)
      (SSet.yonedaEquiv.symm tb.edge))
    (hf : IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    IsIso (homMk e) := by
  let P := truncatedObjectProperty (n : ℤ) X
  have htA := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P ta).1 ha).1
  have htB := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P tb).1 hb).1
  have hqExist : ∃ q : Edge a B, homMk q = homMk f ≫ homMk tb :=
    exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk tb)
  obtain ⟨q, hq⟩ := hqExist
  have hqConn := hX.connectivityAmbient.isNConnective_comp hq.symm hf
    (finite_truncation_unit_isNConnective hX n tb hb)
  have hqInt : IsNConnective (connectivityDegreeOfInt ((n : ℤ) + 1)) q := by
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
      connectivityDegreeOfInt_natCast]
    exact hqConn
  have hqLoc : IsLocalizationMorphism P (SSet.yonedaEquiv.symm q.edge) :=
    (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition P q).2
      ⟨htB, fun _ hz ↦ hX.connectivityAmbient.isIso_nativePrecomposition q hqInt hz⟩
  have hs : homMk ta ≫ homMk e = homMk q := sq.trans hq.symm
  obtain ⟨v, hv⟩ := (hqLoc.bijective_homMk_comp htA).2 (homMk ta)
  change homMk q ≫ v = homMk ta at hv
  refine ⟨⟨v, (ha.bijective_homMk_comp htA).1 ?_,
    (hqLoc.bijective_homMk_comp htB).1 ?_⟩⟩
  · dsimp only
    rw [← Category.assoc, hs, hv, Category.comp_id]
  · dsimp only
    rw [← Category.assoc, hv, hs, Category.comp_id]

end

end HigherToposTheory

/-! ### Part 5: Strict inverse Kan towers & injectively fibrant matching-map reduction (`@Yonoha`, `#3225`) -/

namespace HigherToposTheory.InverseNatKanTower

noncomputable section

attribute [local instance] kanQuillenModelCategory

/-- The adjacent transition map `F(j + 1) ⟶ F(j)` of an inverse sequence `F : ℕᵒᵖ ⥤ SSet.{u}`
(adapted from `@Yonoha`, `#3225#issuecomment-8043729603`). -/
abbrev step (F : ℕᵒᵖ ⥤ SSet.{u}) (j : ℕ) :=
  F.map (homOfLE (Order.le_succ j)).op

/-- Every projection `c.pt ⟶ F(k)` of a limiting cone over an inverse sequence of Kan fibrations
is a Kan fibration (adapted from `@Yonoha`, `#3225#issuecomment-8043729603`). -/
theorem projection_fibration
    (F : ℕᵒᵖ ⥤ SSet.{u}) (c : Cone F) (hc : IsLimit c)
    (hF : ∀ j : ℕ, HomotopicalAlgebra.Fibration (step F j)) (k : ℕ) :
    HomotopicalAlgebra.Fibration (c.π.app (op k)) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  exact InverseNatConnectivity.inverseNatTower_tailProjection_hasLiftingProperty
    i F c hc k (fun j ↦
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (hF (k + j))) i hi)

/-- Stage `j` of an inverse sequence of Kan complexes as an object of `KanCat.{u}` (adapted from
`@Yonoha`, `#3225#issuecomment-8043729603`). -/
@[expose]
def stage (F : ℕᵒᵖ ⥤ SSet.{u})
    (hKan : ∀ j : ℕ, (F.obj (op j)).KanComplex) (j : ℕ) : KanCat.{u} :=
  ⟨F.obj (op j), hKan j⟩

/-- Adjacent transition `stage (j + 1) ⟶ stage j` in `KanCat.{u}` (adapted from `@Yonoha`,
`#3225#issuecomment-8043729603`). -/
@[expose]
def kanStep (F : ℕᵒᵖ ⥤ SSet.{u})
    (hKan : ∀ j : ℕ, (F.obj (op j)).KanComplex) (j : ℕ) :
    stage F hKan (j + 1) ⟶ stage F hKan j :=
  ObjectProperty.homMk (step F j)

/-- The limiting apex `c.pt` as an object of `KanCat.{u}`, fibrant via the Kan fibration
`c.π.app (op 0) : c.pt ⟶ F(0)` (adapted from `@Yonoha`, `#3225#issuecomment-8043729603`). -/
@[expose]
def apex (F : ℕᵒᵖ ⥤ SSet.{u}) (c : Cone F) (hc : IsLimit c)
    (hF : ∀ j : ℕ, HomotopicalAlgebra.Fibration (step F j))
    (hKan : ∀ j : ℕ, (F.obj (op j)).KanComplex) : KanCat.{u} := by
  letI : HomotopicalAlgebra.Fibration (c.π.app (op (0 : ℕ))) :=
    projection_fibration F c hc hF 0
  letI : (F.obj (op (0 : ℕ))).KanComplex := hKan 0
  exact ⟨c.pt, HomotopicalAlgebra.isFibrant_of_fibration (c.π.app (op (0 : ℕ)))⟩

/-- The original cone projection `c.pt ⟶ F(k)` as a morphism in `KanCat.{u}` (adapted from
`@Yonoha`, `#3225#issuecomment-8043729603`). -/
@[expose]
def projection (F : ℕᵒᵖ ⥤ SSet.{u}) (c : Cone F) (hc : IsLimit c)
    (hF : ∀ j : ℕ, HomotopicalAlgebra.Fibration (step F j))
    (hKan : ∀ j : ℕ, (F.obj (op j)).KanComplex) (k : ℕ) :
    apex F c hc hF hKan ⟶ stage F hKan k :=
  ObjectProperty.homMk (c.π.app (op k))

/-- `kanStep` carries the literal underlying simplicial map `step F j` (adapted from `@Yonoha`,
`#3225#issuecomment-8043729603`). -/
@[simp]
theorem kanStep_hom (F : ℕᵒᵖ ⥤ SSet.{u})
    (hKan : ∀ j : ℕ, (F.obj (op j)).KanComplex) (j : ℕ) :
    (kanStep F hKan j).hom = step F j := rfl

/-- `projection` carries the literal underlying simplicial map `c.π.app (op k)` (adapted from
`@Yonoha`, `#3225#issuecomment-8043729603`). -/
@[simp]
theorem projection_hom (F : ℕᵒᵖ ⥤ SSet.{u}) (c : Cone F) (hc : IsLimit c)
    (hF : ∀ j : ℕ, HomotopicalAlgebra.Fibration (step F j))
    (hKan : ∀ j : ℕ, (F.obj (op j)).KanComplex) (k : ℕ) :
    (projection F c hc hF hKan k).hom = c.π.app (op k) := rfl

/-- The actual morphism `p : Y ⟶ Z` in `KanCat.{u}` admits two literal `m`-localization units
and an invertible comparison square in `spaces.{u}` commuting under `spacesEdgeOfHom p` (adapted
from `@Yonoha`, `#3225#issuecomment-8043729603`). -/
@[expose]
def HasIsoTruncationComparison (m : ℕ) {Y Z : KanCat.{u}} (p : Y ⟶ Z) : Prop :=
  ∃ (A B : spaces.{u} _⦋0⦌)
    (ta : Edge (spaces.ofKan Y) A) (tb : Edge (spaces.ofKan Z) B)
    (e : Edge A B),
      (homMk ta ≫ homMk e = homMk (spacesEdgeOfHom p) ≫ homMk tb) ∧
      IsIso (homMk e) ∧
      IsLocalizationMorphism (truncatedObjectProperty (m : ℤ) spaces.{u})
        (SSet.yonedaEquiv.symm ta.edge) ∧
      IsLocalizationMorphism (truncatedObjectProperty (m : ℤ) spaces.{u})
        (SSet.yonedaEquiv.symm tb.edge)

/-- `HasIsoTruncationComparison` implies `PostnikovTowers.IsTruncationEquivalence` on the induced
edge of `spaces.{u}`. -/
theorem HasIsoTruncationComparison.isTruncationEquivalence {m : ℕ} {Y Z : KanCat.{u}} {p : Y ⟶ Z}
    (hp : HasIsoTruncationComparison m p) :
    PostnikovTowers.IsTruncationEquivalence m (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) := by
  obtain ⟨A, B, ta, tb, e, sq, he, ha, hb⟩ := hp
  exact (PostnikovTowers.isTruncationEquivalence_iff_isIso_truncationSquare m
    (spacesEdgeOfHom p) ta tb e sq ha hb).2 he

/-- **Strict Kan-tower projection connectivity** (adapted from `@Yonoha`,
`#3225#issuecomment-8043729603`): if every adjacent transition from cutoff `k` onward has an
invertible `(n + 1)`-truncation comparison, then the original limit projection `c.pt ⟶ F(k)` is
`(n + 1)`-connective in `spaces.{u}`. -/
theorem projection_isNConnective
    (F : ℕᵒᵖ ⥤ SSet.{u}) (c : Cone F) (hc : IsLimit c)
    (hF : ∀ j : ℕ, HomotopicalAlgebra.Fibration (step F j))
    (hKan : ∀ j : ℕ, (F.obj (op j)).KanComplex) (n k : ℕ)
    (hT : ∀ j : ℕ, HasIsoTruncationComparison (n + 1) (kanStep F hKan (k + j))) :
    IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (projection F c hc hF hKan k)) := by
  let : HomotopicalAlgebra.Fibration (projection F c hc hF hKan k).hom :=
    projection_fibration F c hc hF k
  refine (isNConnective_spacesEdgeOfHom_iff (projection F c hc hF hKan k) _).2 ?_
  intro r hr
  have hr' : r ≤ n + 1 := WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 hr)
  change HasLiftingProperty (SSet.boundary.{u} r).ι (c.π.app (op k))
  refine InverseNatConnectivity.inverseNatTower_tailProjection_hasLiftingProperty
    (SSet.boundary.{u} r).ι F c hc k ?_
  intro j
  obtain ⟨A, B, ta, tb, e, sq, he, ha, hb⟩ := hT j
  let : HomotopicalAlgebra.Fibration (kanStep F hKan (k + j)).hom := hF (k + j)
  exact hasLiftingProperty_boundary_of_iso_truncationSquare isInfinityTopos_spaces
    (n + 1) (kanStep F hKan (k + j)) ta tb e sq he ha hb r hr'

/-- **Strict Kan-tower criterion `(*)` in `spaces.{u}`** (adapted from `@Yonoha`,
`#3225#issuecomment-8043729603`): if the given limiting tower of Kan fibrations has eventually
invertible `(n + 1)`-truncation comparisons from cutoff `k` onward, then *any supplied*
`n`-truncation comparison of its original limit projection `c.pt ⟶ F(k)` is an equivalence. -/
theorem projection_isIso_truncationComparison
    (F : ℕᵒᵖ ⥤ SSet.{u}) (c : Cone F) (hc : IsLimit c)
    (hF : ∀ j : ℕ, HomotopicalAlgebra.Fibration (step F j))
    (hKan : ∀ j : ℕ, (F.obj (op j)).KanComplex) (n k : ℕ)
    (hT : ∀ j : ℕ, HasIsoTruncationComparison (n + 1) (kanStep F hKan (k + j)))
    {A B : spaces.{u} _⦋0⦌}
    (ta : Edge (spaces.ofKan (apex F c hc hF hKan)) A)
    (tb : Edge (spaces.ofKan (stage F hKan k)) B)
    (e : Edge A B)
    (sq : homMk ta ≫ homMk e =
      homMk (spacesEdgeOfHom (projection F c hc hF hKan k)) ≫ homMk tb)
    (ha : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) spaces.{u})
      (SSet.yonedaEquiv.symm ta.edge))
    (hb : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) spaces.{u})
      (SSet.yonedaEquiv.symm tb.edge)) :
    IsIso (homMk e) :=
  isIso_truncationSquare_of_isNConnective isInfinityTopos_spaces n
    (spacesEdgeOfHom (projection F c hc hF hKan k)) ta tb e sq ha hb
    (projection_isNConnective F c hc hF hKan n k hT)

/-- The immediate predecessor `(j → j + 1)` in the proper incoming slice of `j + 1` in `ℕ`
(adapted from `@Yonoha`, `#3225#issuecomment-8043847176`). -/
@[expose]
def predecessor (j : ℕ) : (properIncoming (j + 1)).FullSubcategory :=
  ⟨Over.mk (homOfLE (Order.le_succ j)), Nat.ne_of_lt (Nat.lt_succ_self j)⟩

/-- `predecessor j` is terminal in `(properIncoming (j + 1)).FullSubcategory` (adapted from
`@Yonoha`, `#3225#issuecomment-8043847176`). -/
def predecessor_terminal (j : ℕ) : IsTerminal (predecessor j) :=
  IsTerminal.ofUniqueHom (fun a ↦ by
    have hle : a.obj.left ≤ j + 1 := leOfHom a.obj.hom
    have hne : a.obj.left ≠ j + 1 := a.property
    have hprev : a.obj.left ≤ j := by omega
    exact ObjectProperty.homMk (Over.homMk (homOfLE hprev) (Subsingleton.elim _ _)))
    (fun a m ↦ by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      apply Subsingleton.elim)

/-- **Matching-map reduction for injectively fibrant inverse sequences** (adapted from `@Yonoha`,
`#3225#issuecomment-8043847176`): for any injectively fibrant inverse sequence
`R : ℕᵒᵖ ⥤ SSet.{u}`, every adjacent transition `R(j + 1) ⟶ R(j)` is a Kan fibration. -/
theorem injectivelyFibrant_transition_fibration
    (R : ℕᵒᵖ ⥤ SSet.{u}) (hR : IsInjectivelyFibrant R) (j : ℕ) :
    HomotopicalAlgebra.Fibration (R.map (homOfLE (Order.le_succ j)).op) := by
  let T := (Functor.const ℕᵒᵖ).obj (⊤_ SSet.{u})
  let t : IsTerminal T := Functor.isTerminalConst ℕᵒᵖ terminalIsTerminal
  let q := t.from R
  let hJ : HasForwardArrows ℕ :=
    ⟨fun f ↦ leOfHom f, fun f ↦ Subsingleton.elim _ _⟩
  have hq : injectiveFibrations ℕᵒᵖ SSet.{u} q := hR
  have hf := (injectiveFibrations_iff_relativeMatchingMap hJ q).1 hq (j + 1)
  let pre := op (predecessor j)
  have hp : IsInitial pre := (predecessor_terminal j).op
  have hπT : IsIso (limit.π (matchingDiagram (j + 1) T) pre) :=
    (limit.isLimit _).isIso_π_app_of_isInitial _ hp
  have hπR : IsIso (limit.π (matchingDiagram (j + 1) R) pre) :=
    (limit.isLimit _).isIso_π_app_of_isInitial _ hp
  have hTcomp : IsIso
      (matchingMap (j + 1) T ≫ limit.π (matchingDiagram (j + 1) T) pre) := by
    rw [matchingMap_π]
    change IsIso (𝟙 (⊤_ SSet.{u}))
    infer_instance
  have hT : IsIso (matchingMap (j + 1) T) :=
    IsIso.of_isIso_comp_right (matchingMap (j + 1) T)
      (limit.π (matchingDiagram (j + 1) T) pre)
  have hcomp1 : HomotopicalAlgebra.Fibration (relativeMatchingMap (j + 1) q ≫
      pullback.snd (matchingMap (j + 1) T) ((matchingFunctor (j + 1)).map q)) :=
    inferInstance
  have hm : HomotopicalAlgebra.Fibration (matchingMap (j + 1) R) := by
    simpa only [relativeMatchingMap_snd] using hcomp1
  have hcomp : HomotopicalAlgebra.Fibration
      (matchingMap (j + 1) R ≫ limit.π (matchingDiagram (j + 1) R) pre) :=
    inferInstance
  rwa [matchingMap_π] at hcomp

/-- Every stage `R(j)` of an injectively fibrant inverse sequence `R : ℕᵒᵖ ⥤ SSet.{u}` is a Kan
complex (transported via `AsSmall.equiv` and `injectiveFibrations_whiskerLeft_of_adjunction` from
`kanComplex_obj_of_isInjectivelyFibrant`). -/
theorem injectivelyFibrant_stage_kanComplex
    (R : ℕᵒᵖ ⥤ SSet.{u}) (hR : IsInjectivelyFibrant R) (j : ℕ) :
    (R.obj (op j)).KanComplex := by
  let e : ℕᵒᵖ ≌ AsSmall.{u} ℕᵒᵖ := AsSmall.equiv
  have hR' : IsInjectivelyFibrant (e.inverse ⋙ R) := by
    have h := injectiveFibrations_whiskerLeft_of_adjunction e.symm.toAdjunction hR
    have hEq :
        Functor.whiskerLeft e.inverse
          ((Functor.isTerminalConst ℕᵒᵖ (terminalIsTerminal (C := SSet.{u}))).from R) =
        (Functor.isTerminalConst (AsSmall.{u} ℕᵒᵖ) (terminalIsTerminal (C := SSet.{u}))).from
          (e.inverse ⋙ R) :=
      (Functor.isTerminalConst (AsSmall.{u} ℕᵒᵖ) (terminalIsTerminal (C := SSet.{u}))).hom_ext _ _
    simpa [IsInjectivelyFibrant, hEq] using h
  exact kanComplex_obj_of_isInjectivelyFibrant hR' (e.functor.obj (op j))

/-- Combined injectively fibrant inverse-sequence projection fibration: every projection
`c.pt ⟶ R(k)` of a limiting cone over an injectively fibrant inverse sequence is a Kan
fibration. -/
theorem injectivelyFibrant_projection_fibration
    (R : ℕᵒᵖ ⥤ SSet.{u}) (hR : IsInjectivelyFibrant R)
    (c : Cone R) (hc : IsLimit c) (k : ℕ) :
    HomotopicalAlgebra.Fibration (c.π.app (op k)) :=
  projection_fibration R c hc (injectivelyFibrant_transition_fibration R hR) k

/-- Combined injectively fibrant inverse-sequence projection connectivity: both Kan-stage and
Kan-fibration hypotheses are discharged automatically from `hR : IsInjectivelyFibrant R`. -/
theorem injectivelyFibrant_projection_isNConnective
    (R : ℕᵒᵖ ⥤ SSet.{u}) (hR : IsInjectivelyFibrant R)
    (c : Cone R) (hc : IsLimit c) (n k : ℕ)
    (hT : ∀ j : ℕ, HasIsoTruncationComparison (n + 1)
      (kanStep R (injectivelyFibrant_stage_kanComplex R hR) (k + j))) :
    IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (projection R c hc
        (injectivelyFibrant_transition_fibration R hR)
        (injectivelyFibrant_stage_kanComplex R hR) k)) :=
  projection_isNConnective R c hc
    (injectivelyFibrant_transition_fibration R hR)
    (injectivelyFibrant_stage_kanComplex R hR) n k hT

/-- Combined injectively fibrant inverse-sequence criterion `(*)` in `spaces.{u}`: if an
injectively fibrant inverse sequence `R : ℕᵒᵖ ⥤ SSet.{u}` has eventually invertible
`(n + 1)`-truncation comparisons from cutoff `k` onward, then *any supplied* `n`-truncation
comparison of its original limit projection `c.pt ⟶ R(k)` is an equivalence. -/
theorem injectivelyFibrant_projection_isIso_truncationComparison
    (R : ℕᵒᵖ ⥤ SSet.{u}) (hR : IsInjectivelyFibrant R)
    (c : Cone R) (hc : IsLimit c) (n k : ℕ)
    (hT : ∀ j : ℕ, HasIsoTruncationComparison (n + 1)
      (kanStep R (injectivelyFibrant_stage_kanComplex R hR) (k + j)))
    {A B : spaces.{u} _⦋0⦌}
    (ta : Edge (spaces.ofKan (apex R c hc
      (injectivelyFibrant_transition_fibration R hR)
      (injectivelyFibrant_stage_kanComplex R hR))) A)
    (tb : Edge (spaces.ofKan (stage R (injectivelyFibrant_stage_kanComplex R hR) k)) B)
    (e : Edge A B)
    (sq : homMk ta ≫ homMk e =
      homMk (spacesEdgeOfHom (projection R c hc
        (injectivelyFibrant_transition_fibration R hR)
        (injectivelyFibrant_stage_kanComplex R hR) k)) ≫ homMk tb)
    (ha : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) spaces.{u})
      (SSet.yonedaEquiv.symm ta.edge))
    (hb : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) spaces.{u})
      (SSet.yonedaEquiv.symm tb.edge)) :
    IsIso (homMk e) :=
  projection_isIso_truncationComparison R c hc
    (injectivelyFibrant_transition_fibration R hR)
    (injectivelyFibrant_stage_kanComplex R hR) n k hT ta tb e sq ha hb

end

end HigherToposTheory.InverseNatKanTower
