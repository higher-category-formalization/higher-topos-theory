module

public import HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
public import HigherToposTheory.Chapter5.LocalizationUniversalProperty
public import HigherToposTheory.Chapter5.StronglySaturatedPreimages
public import HigherToposTheory.Chapter6.CechMonomorphism
public import HigherToposTheory.Chapter6.LTopSheafAccessibleReflector
public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
public import HigherToposTheory.Chapter6.LargeSheafification
public import HigherToposTheory.Chapter6.LeftExactLocalizations
public import HigherToposTheory.Chapter6.SliceTopoi

import HigherToposTheory.Chapter5.ConeMorphisms
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.StronglySaturatedClosure
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter6.LargeSheafTopoi
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits
import HigherToposTheory.Chapter7.SheafStalks
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Left exactness and colimit-preserving restrictions of `Shv̂(LTopᵒᵖ)`

This module implements the left-exactness and colimit-preservation half (**Unit B**) of the
alternative accessible-localization and jointly-conservative-restrictions route toward
[HTT Lemma 6.3.5.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=647) (April 9, 2017,
printed p. 629) proposed by `@Yonoha` on Hub `#3665`:
<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3665#issuecomment-8164999272>
(Hub `#5347`, `Refs #3665`). This alternative route replaces the printed argument through sections
and Proposition 5.4.7.11 without resolving the printed-route issue.

## Mathematical architecture

Let `u` be the original universe and `u + 1` the enlarged universe. Write
`lTopPresheaves.{u} := Fun(LTop.{u}, spaces.{u + 1})` and
`lTopSheaves.{u} = Shv̂(LTopᵒᵖ) ⊆ lTopPresheaves.{u}` (`LTopUniversalSheafMorphisms.lTopSheaves`).

### Unconditional results

1. **Raw restriction and local sheafification (unconditional).**
   For every ∞-topos `X` in universe `u`, the raw restriction
   `r_X = lTopRawRestriction hX : lTopPresheaves.{u} ⟶ printedPresheaves X`
   along `etaleSliceFunctor hX` preserves all `(u + 1)`-small colimits and is left exact.
   Composing with the large-universe sheafification reflector
   `ℓ_X = lTopLocalSheafifier hX : printedPresheaves X ⟶ largeSheaves.{u} X`
   (`LargeUniverseToposSheaves.exists_leftExact_leftAdjoint_largeSheaves_ι`) gives
   `λ_X = lTopLocalComposite hX := r_X ≫ ℓ_X`, which preserves `(u + 1)`-small colimits, is left
   exact, and agrees up to homotopy with `lTopSheafRestriction hX` on `lTopSheaves.{u}`
   (`areHomotopic_lTopSheaves_ι_comp_localComposite`).
2. **Joint conservativity of `lTopSheafRestriction` (unconditional).**
   Because `etaleSliceFunctor hX` sends a final object `1_X` of `X` to an object equivalent to
   `X` in `LTop.{u}` (`exists_etaleSliceFunctor_iso_of_mem_LTop`), an edge `e` in `lTopSheaves.{u}`
   is an equivalence if and only if `e ≫ lTopSheafRestriction hX` is an equivalence in
   `largeSheaves.{u} X` for every ∞-topos `X` (`isEquivalenceEdge_lTopSheaves_iff_restrictions`).
3. **Representable-chart descent for `ℓ_X` (unconditional).**
   Unconditionally (`isEquivalenceEdge_lTopLocalSheafifier_of_representablePullbacks`), an edge
   `u : A ⟶ B` in `printedPresheaves X` is inverted by `ℓ_X` as soon as every pullback of `u`
   along a representable chart `y_X(V) ⟶ B` is inverted by `ℓ_X` (via Yoneda density
   `isColimitDiagram_printedYonedaDensityCone` and descent of equivalences along universal
   colimits in the large ∞-topos `largeSheaves.{u} X`,
   `isEquivalenceEdge_apex_of_isCartesianTransformation`).

### Conditional results (under explicit generator-inversion, factorization, or charts hypotheses)

4. **Generator inversion by `λ_X` (conditional on `HasSlicePullbackColimitCharts`).**
   Given the coherent slice-pullback colimit-chart condition `HasSlicePullbackColimitCharts g`
   (requiring a coherent Yoneda image `w ≫ y_X` of a `u`-small colimit cone `(W_i → V)` in `X`
   for every indicated Cartesian pullback along a representable chart `y_X(V) ⟶ target(r_X g)`),
   universality of presheaf colimits (`printedPresheaves_hasSmallUniversalColimits`), preservation
   of `u`-small colimits by `smallToLargeSheaves X` (`preservesSmallColimits_smallToLargeSheaves`),
   and `CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram` prove that `g` is inverted
   by `λ_X` (`isEquivalenceEdge_lTopLocalComposite_of_slicePullbackColimitCharts`).
   Note that while `#4991` (HTT Remark 6.3.5.10) concerns full faithfulness of the **lifted**
   étale slice functor `Xᵒᵖ ⟶ (LTop^ét)_{X/}` over the base `X` — distinct from full faithfulness
   of the bare functor `etaleSliceFunctor hX : U(X)ᵒᵖ ⟶ LTop`, which is not available —
   `HasSlicePullbackColimitCharts` remains an open input for this alternative assembly.
5. **Factorization, colimit preservation of `lTopSheafRestriction`, left exactness of `L`, and
   `IsInfinityTopos (lTopSheaves)` (conditional on generator inversion / local factorizations /
   `HasSlicePullbackColimitCharts`).**
   - Under localization-edge inversion (`hInv`, derived from generator inversion via
     `invertsLocalizationEdges_lTopLocalComposite`), the localization universal property yields
     `AreHomotopic (L ≫ lTopSheafRestriction hX) (lTopLocalComposite hX)`
     (`areHomotopic_reflector_comp_lTopSheafRestriction`).
   - Under a factorization `hFac : AreHomotopic (L ≫ lTopSheafRestriction hX) (lTopLocalComposite hX)`,
     `lTopSheafRestriction hX` preserves `(u + 1)`-small colimits
     (`preservesSmallColimits_lTopSheafRestriction_of_factorization`).
   - Under factorizations `hFac` for all ∞-topoi `X`, joint conservativity yields
     `invertedArrows L = ⋂_X invertedArrows λ_X`
     (`invertedArrows_reflector_eq_iInter_localComposites`), which is pullback-stable because each
     `λ_X` is left exact (`isPullbackStableArrowClass_invertedArrows_reflector`); HTT Proposition
     6.2.1.1 then yields `IsLeftExact L` (`isLeftExact_reflector_of_localFactorizations`), and
     `isInfinityTopos_of_presheafEquivalence` yields
     `IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2})`
     (`LTopSheafAccessibleReflectorData.lemma_6_3_5_21`).
6. **Direct instantiation with Unit A (`LTopSheafAccessibleReflector`).**
   `lTopSheafAccessibleReflectorData.{u}` wires `LTopSheafAccessibleReflector`'s
   `rTopSmallModel.{u}`, `lTopSheafGenerators.{u}`, and `lTopSheafReflector.{u}` directly into
   Section 4, yielding `areHomotopic_lTopSheafReflector_comp_lTopSheafRestriction`,
   `preservesSmallColimits_lTopSheafRestriction_of_slicePullbackCharts`,
   `isLeftExact_lTopSheafReflector_of_slicePullbackCharts`,
   `isInfinityTopos_lTopSheaves_of_slicePullbackCharts`, and
   `lemma_6_3_5_21_of_slicePullbackCharts`, conditional on the remaining charts input
   `∀ g ∈ lTopSheafGenerators.{u}, HasSlicePullbackColimitCharts.{u} g`.

## Attribution

- Mathematical route (accessible localization, generator inversion via representable charts and
  slice base change, factorization `λ_X ≃ R_X L`, and joint conservativity at `1_X`): `@Yonoha`,
  Hub `#3665`,
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3665#issuecomment-8164999272>.
- Built on mounted Book modules (`LTopUniversalSheafMorphisms`, `LargeSheafification`,
  `LargeSheafTopoi`, `LeftExactLocalizations`, `CechMonomorphism`, `EtaleSliceFunctor`,
  `LocalizationUniversalProperty`, `StronglySaturatedPreimages`, `SliceTopoi`) and
  `LeanFormalizations.Quasicategories.PointwiseIsomorphisms`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.LTopSheafLeftExactness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Ambient presheaves, raw restrictions, and local sheafifications `λ_X = ℓ_X r_X` -/

private theorem small_finite_succ (A : SSet.{u + 2}) [A.Finite] :
    FunctorToTypes.Small.{u + 1} A :=
  fun _ ↦ inferInstance

private theorem small_u_to_succ {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u + 1} K := fun d ↦ by
  let : Small.{u} (K.obj d) := hK d
  exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)

private theorem isFullyFaithful_lTopSheaves_ι :
    SimplicialMap.IsFullyFaithful lTopSheaves.{u}.ι := by
  unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop
  exact isFullyFaithful_fullSubcategory_ι _

/-- `Fun(LTop.{u}, spaces.{u + 1})` admits all `(u + 1)`-small colimits, computed pointwise in
`spaces.{u + 1}`. -/
theorem admitsSmallColimits_lTopPresheaves :
    PresheafAmbient.AdmitsSmallColimits.{u + 1, u + 2} lTopPresheaves.{u} := by
  intro K _ d
  exact exists_colimitDiagram_functorSpaces d

/-- `Fun(LTop.{u}, spaces.{u + 1})` admits all `(u + 1)`-small limits, computed pointwise in
`spaces.{u + 1}`. -/
theorem exists_limitDiagram_lTopPresheaves {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K]
    (p : K ⟶ lTopPresheaves.{u}) :
    ∃ c : simplicialLeftCone K ⟶ lTopPresheaves.{u},
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c :=
  exists_limitDiagram_functorSimplicialSet p fun a ↦ by
    obtain ⟨c, hc, -, hlim⟩ := exists_limitDiagram_spaces (p ≫ evalAtVertex a spaces.{u + 1})
    exact ⟨c, hc, hlim⟩

/-- `Fun(LTop.{u}, spaces.{u + 1})` admits all finite limits. -/
theorem admitsFiniteColimits_op_lTopPresheaves :
    AdmitsFiniteColimits lTopPresheaves.{u}.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  let : FunctorToTypes.Small.{u + 1} K := small_finite_succ K
  obtain ⟨c, hc, hlim⟩ := exists_limitDiagram_lTopPresheaves p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

private theorem pre_comp_evalAtVertex_local {A B D : SSet.{u + 2}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (pre f).app D ≫ evalAtVertex a D = evalAtVertex (f.app (op ⦋0⦌) a) D := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre f).app D), uncurry_pre_app, uncurry_id_eq_ev,
    ← Category.assoc]
  have h : lift (SSet.const a) (𝟙 ((ihom B).obj D)) ≫ (f ▷ (ihom B).obj D) =
      lift (SSet.const (f.app (op ⦋0⦌) a)) (𝟙 ((ihom B).obj D)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  rw [h, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

/-- Raw restriction `r_X : Fun(LTop.{u}, spaces.{u + 1}) ⟶ printedPresheaves X` along the
classifying étale slice functor `etaleSliceFunctor hX : (U X)ᵒᵖ ⟶ LTop.{u}`. -/
abbrev lTopRawRestriction {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    lTopPresheaves.{u} ⟶ printedPresheaves X :=
  (pre (etaleSliceFunctor hX)).app spaces.{u + 1}

/-- Raw restriction `r_X` preserves all `(u + 1)`-small colimits (computed pointwise in
`spaces.{u + 1}`). -/
theorem preservesSmallColimits_lTopRawRestriction {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopRawRestriction.{u} hX) := by
  intro K _ q hq
  apply (isColimitDiagram_functorSpaces_iff (q ≫ lTopRawRestriction.{u} hX)).2
  intro s
  have hEv : (q ≫ lTopRawRestriction.{u} hX) ≫ evalAtVertex s spaces.{u + 1} =
      q ≫ evalAtVertex ((etaleSliceFunctor hX).app (op ⦋0⦌) s) spaces.{u + 1} := by
    rw [Category.assoc, pre_comp_evalAtVertex_local]
  rw [hEv]
  exact (isColimitDiagram_functorSpaces_iff q).1 hq _

/-- Raw restriction `r_X` is left exact (preserves all finite limits, computed pointwise in
`spaces.{u + 1}`). -/
theorem isLeftExact_lTopRawRestriction {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsLeftExact (lTopRawRestriction.{u} hX) := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    admitsFiniteColimits_op_lTopPresheaves.{u} (lTopRawRestriction.{u} hX)).2 fun K _ q hq ↦ ?_
  let : FunctorToTypes.Small.{u + 1} K := small_finite_succ K
  have hEvalLTop : ∀ a : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex a spaces.{u + 1}) :=
    (isLimitDiagram_functor_iff q fun a ↦ by
      obtain ⟨c, hc, -, hlim⟩ := exists_limitDiagram_spaces (K := K)
        ((simplicialLeftConeDiagram.app K ≫ q) ≫ evalAtVertex a spaces.{u + 1})
      exact ⟨c, hc, hlim⟩).1 hq
  refine isLimitDiagram_functor_of_pointwise (q ≫ lTopRawRestriction.{u} hX) fun s ↦ ?_
  have hEv : (q ≫ lTopRawRestriction.{u} hX) ≫ evalAtVertex s spaces.{u + 1} =
      q ≫ evalAtVertex ((etaleSliceFunctor hX).app (op ⦋0⦌) s) spaces.{u + 1} := by
    rw [Category.assoc, pre_comp_evalAtVertex_local]
  rw [hEv]
  exact hEvalLTop _

/-- The large-universe sheafification reflector `ℓ_X : printedPresheaves X ⟶ largeSheaves.{u} X`
from HTT Lemma 6.3.5.28(1) (`exists_leftExact_leftAdjoint_largeSheaves_ι`). -/
def lTopLocalSheafifier {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2}) :=
  have : X.Quasicategory := hX.quasicategory
  (exists_leftExact_leftAdjoint_largeSheaves_ι hX).choose

/-- `lTopLocalSheafifier hX` is left adjoint to `(largeSheaves.{u} X).ι`. -/
theorem isQuasicategoryLeftAdjoint_lTopLocalSheafifier {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsQuasicategoryLeftAdjoint (lTopLocalSheafifier.{u} hX) (largeSheaves.{u} X).ι :=
  have : X.Quasicategory := hX.quasicategory
  (exists_leftExact_leftAdjoint_largeSheaves_ι hX).choose_spec.1

/-- `lTopLocalSheafifier hX` is left exact. -/
theorem isLeftExact_lTopLocalSheafifier {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsLeftExact (lTopLocalSheafifier.{u} hX) :=
  have : X.Quasicategory := hX.quasicategory
  (exists_leftExact_leftAdjoint_largeSheaves_ι hX).choose_spec.2.1

/-- `lTopLocalSheafifier hX` preserves all `(u + 1)`-small colimits. -/
theorem preservesSmallColimits_lTopLocalSheafifier {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopLocalSheafifier.{u} hX) := by
  intro K _ q hq
  exact (isQuasicategoryLeftAdjoint_lTopLocalSheafifier hX).isColimitDiagram_comp q hq

/-- Composing `printedYonedaEmbedding X` with `lTopLocalSheafifier hX` is homotopic to
`smallToLargeSheaves.{u} X`. -/
theorem areHomotopic_printedYoneda_lTopLocalSheafifier {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    let : X.Quasicategory := hX.quasicategory
    AreHomotopic (printedYonedaEmbedding X ≫ lTopLocalSheafifier.{u} hX)
      (smallToLargeSheaves.{u} X) := by
  let : X.Quasicategory := hX.quasicategory
  exact (exists_leftExact_leftAdjoint_largeSheaves_ι hX).choose_spec.2.2

/-- The local sheafification composite `λ_X = ℓ_X ∘ r_X : Fun(LTop.{u}, spaces.{u + 1}) ⟶ largeSheaves.{u} X`. -/
@[expose] def lTopLocalComposite {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    lTopPresheaves.{u} ⟶ (largeSheaves.{u} X : SSet.{u + 2}) :=
  lTopRawRestriction.{u} hX ≫ lTopLocalSheafifier.{u} hX

/-- `λ_X = lTopLocalComposite hX` preserves all `(u + 1)`-small colimits. -/
theorem preservesSmallColimits_lTopLocalComposite {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopLocalComposite.{u} hX) :=
  preservesSmallColimits_comp (preservesSmallColimits_lTopRawRestriction hX)
    (preservesSmallColimits_lTopLocalSheafifier hX)

/-- `λ_X = lTopLocalComposite hX` is left exact. -/
theorem isLeftExact_lTopLocalComposite {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsLeftExact (lTopLocalComposite.{u} hX) :=
  (isLeftExact_lTopRawRestriction hX).comp (isLeftExact_lTopLocalSheafifier hX)

/-- On global sheaves `lTopSheaves.{u}`, `λ_X = ℓ_X ∘ r_X` agrees up to homotopy with the original
restriction functor `lTopSheafRestriction hX` (since raw local restrictions of global sheaves are
already self-sheaves). -/
theorem areHomotopic_lTopSheaves_ι_comp_localComposite {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    AreHomotopic (lTopSheaves.{u}.ι ≫ lTopLocalComposite.{u} hX)
      (lTopSheafRestriction.{u} hX) := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hEq : lTopSheaves.{u}.ι ≫ lTopLocalComposite.{u} hX =
      lTopSheafRestriction.{u} hX ≫ ((largeSheaves.{u} X).ι ≫ lTopLocalSheafifier.{u} hX) := by
    rw [lTopLocalComposite, ← Category.assoc, ← lTopSheafRestriction_ι hX, Category.assoc]
  rw [hEq]
  have hRefl : AreHomotopic
      (lTopSheafRestriction.{u} hX ≫ ((largeSheaves.{u} X).ι ≫ lTopLocalSheafifier.{u} hX))
      (lTopSheafRestriction.{u} hX ≫ 𝟙 (largeSheaves.{u} X : SSet.{u + 2})) :=
    (areHomotopic_ι_comp_reflector
      (isQuasicategoryLeftAdjoint_lTopLocalSheafifier hX)).comp_left (lTopSheafRestriction.{u} hX)
  rwa [Category.comp_id] at hRefl

/-! ### Section 2: Unconditional joint conservativity of `lTopSheafRestriction` -/

private theorem isEquivalenceEdge_of_comp_functor {C D : SSet.{u + 2}} [C.Quasicategory]
    [D.Quasicategory] {e : (Δ[1] : SSet.{u + 2}) ⟶ C} (he : IsEquivalenceEdge e) (F : C ⟶ D) :
    IsEquivalenceEdge (e ≫ F) := by
  let a := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have hmap : (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ F))).edge = (a.map F).edge :=
    SSet.yonedaEquiv_comp e F
  have : IsIso (SSet.HomotopyCategory.homMk a) := he
  exact isIso_homMk_of_edge_eq (a.map F) _ hmap.symm
    ((SSet.mapHomotopyCategory F).map_isIso (SSet.HomotopyCategory.homMk a))

private theorem isEquivalenceEdge_iff_comp_fullSubcategory_ι {C : SSet.{u + 2}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (fullSubcategory C P : SSet.{u + 2})) :
    IsEquivalenceEdge e ↔ IsEquivalenceEdge (e ≫ (fullSubcategory C P).ι) := by
  let : (fullSubcategory C P : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory P
  refine ⟨fun h ↦ isEquivalenceEdge_of_comp_functor h _, fun h ↦ ?_⟩
  let a := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have hmap : (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ (fullSubcategory C P).ι))).edge =
      (a.map (fullSubcategory C P).ι).edge := SSet.yonedaEquiv_comp e _
  have hIso : IsIso ((SSet.mapHomotopyCategory (fullSubcategory C P).ι).map
      (SSet.HomotopyCategory.homMk a)) :=
    isIso_homMk_of_edge_eq _ (a.map (fullSubcategory C P).ι) hmap h
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  let : (SSet.mapHomotopyCategory (fullSubcategory C P).ι).Full := ff.full
  let : (SSet.mapHomotopyCategory (fullSubcategory C P).ι).Faithful := ff.faithful
  exact isIso_of_reflects_iso (SSet.HomotopyCategory.homMk a)
    (SSet.mapHomotopyCategory (fullSubcategory C P).ι)

private theorem stdSimplex_hom_eq_const_local {n m : ℕ} (f : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (k : Fin (m + 1)) (h : ∀ i, f.toOrderHom i = k) :
    stdSimplex.{u + 2}.map f = SSet.const (stdSimplex.obj₀Equiv.symm k) := by
  have hf : f = SimplexCategory.const ⦋n⦌ ⦋m⦌ k := by
    ext i; exact congrArg Fin.val (h i)
  subst hf
  ext d x; apply SSet.stdSimplex.ext; intro i; rfl

private theorem stdSimplex_hom_eq_id_local {n : ℕ} (f : (⦋n⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (h : ∀ i, f.toOrderHom i = i) :
    stdSimplex.{u + 2}.map f = 𝟙 (Δ[n] : SSet.{u + 2}) := by
  have hf : f = 𝟙 ⦋n⦌ := by
    ext i; exact congrArg Fin.val (h i)
  subst hf
  exact CategoryTheory.Functor.map_id stdSimplex.{u + 2} ⦋n⦌

private theorem evalAtVertex_eq_pointwiseEvaluation {P Q : SSet.{u + 2}} (a : P _⦋0⦌) :
    evalAtVertex a Q = LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation P Q a :=
  rfl

private theorem cubeTriangle_diag_local :
    stdSimplex.δ (1 : Fin 3) ≫ UniversalToposSheafMorphisms.cubeUpperTriangle.{u + 2} =
      stdSimplex.δ (1 : Fin 3) ≫ UniversalToposSheafMorphisms.cubeLowerTriangle.{u + 2} := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [UniversalToposSheafMorphisms.cubeUpperTriangle,
      UniversalToposSheafMorphisms.cubeLowerTriangle]
    rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
    change stdSimplex.{u + 2}.map _ ≫ stdSimplex.{u + 2}.map _ =
      stdSimplex.{u + 2}.map _ ≫ stdSimplex.{u + 2}.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1; ext i; fin_cases i <;> rfl
  · dsimp only [UniversalToposSheafMorphisms.cubeUpperTriangle,
      UniversalToposSheafMorphisms.cubeLowerTriangle]
    rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
    change stdSimplex.{u + 2}.map _ ≫ stdSimplex.{u + 2}.map _ =
      stdSimplex.{u + 2}.map _ ≫ stdSimplex.{u + 2}.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1; ext i; fin_cases i <;> rfl

private theorem cubeUpperTriangle_δ₂_local :
    stdSimplex.δ (2 : Fin 3) ≫ UniversalToposSheafMorphisms.cubeUpperTriangle.{u + 2} =
      SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [UniversalToposSheafMorphisms.cubeUpperTriangle]
    rw [Category.assoc, lift_fst, SSet.ι₀_fst]
    exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
      (stdSimplex_hom_eq_id_local _ (by decide))
  · dsimp only [UniversalToposSheafMorphisms.cubeUpperTriangle]
    rw [Category.assoc, lift_snd, SSet.ι₀_snd]
    exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
      (stdSimplex_hom_eq_const_local _ 0 (by decide))

private theorem cubeUpperTriangle_δ₀_local :
    stdSimplex.δ (0 : Fin 3) ≫ UniversalToposSheafMorphisms.cubeUpperTriangle.{u + 2} =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [UniversalToposSheafMorphisms.cubeUpperTriangle, leftCylinderEndpoint]
    rw [Category.assoc, lift_fst, lift_fst]
    exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
      (stdSimplex_hom_eq_const_local _ 1 (by decide))
  · dsimp only [UniversalToposSheafMorphisms.cubeUpperTriangle, leftCylinderEndpoint]
    rw [Category.assoc, lift_snd, lift_snd]
    exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
      (stdSimplex_hom_eq_id_local _ (by decide))

private theorem cubeLowerTriangle_δ₂_local :
    stdSimplex.δ (2 : Fin 3) ≫ UniversalToposSheafMorphisms.cubeLowerTriangle.{u + 2} =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [UniversalToposSheafMorphisms.cubeLowerTriangle, leftCylinderEndpoint]
    rw [Category.assoc, lift_fst, lift_fst]
    exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
      (stdSimplex_hom_eq_const_local _ 0 (by decide))
  · dsimp only [UniversalToposSheafMorphisms.cubeLowerTriangle, leftCylinderEndpoint]
    rw [Category.assoc, lift_snd, lift_snd]
    exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
      (stdSimplex_hom_eq_id_local _ (by decide))

private theorem cubeLowerTriangle_δ₀_local :
    stdSimplex.δ (0 : Fin 3) ≫ UniversalToposSheafMorphisms.cubeLowerTriangle.{u + 2} =
      SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [UniversalToposSheafMorphisms.cubeLowerTriangle]
    rw [Category.assoc, lift_fst, SSet.ι₁_fst]
    exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
      (stdSimplex_hom_eq_id_local _ (by decide))
  · dsimp only [UniversalToposSheafMorphisms.cubeLowerTriangle]
    rw [Category.assoc, lift_snd, SSet.ι₁_snd]
    exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
      (stdSimplex_hom_eq_const_local _ 1 (by decide))

private theorem isEquivalenceEdge_evalAtVertex_of_iso {A Q : SSet.{u + 2}}
    [A.Quasicategory] [Q.Quasicategory]
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (ihom A).obj Q) {x y : A _⦋0⦌}
    (iso : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hy : IsEquivalenceEdge (e ≫ evalAtVertex y Q)) :
    IsEquivalenceEdge (e ≫ evalAtVertex x Q) := by
  let : ((ihom A).obj Q).Quasicategory := functorSimplicialSet_quasicategory A Q
  let f : (Δ[1] : SSet.{u + 2}) ⟶ A :=
    SSet.yonedaEquiv.symm (exists_edge_of_homotopyCategory_hom iso.hom).choose.edge
  have hf_iso : IsEquivalenceEdge f := by
    have hE := (exists_edge_of_homotopyCategory_hom iso.hom).choose_spec
    have h1 : IsIso (SSet.HomotopyCategory.homMk
        (exists_edge_of_homotopyCategory_hom iso.hom).choose) := by
      rw [hE]; infer_instance
    exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm h1
  have hf_src : edgeSource f = x := by
    have hE := (exists_edge_of_homotopyCategory_hom iso.hom).choose.src_eq
    have hδ : A.δ 1 (SSet.yonedaEquiv f) = edgeSource f := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
    rw [← hδ, Equiv.apply_symm_apply]
    exact hE
  have hf_tgt : edgeTarget f = y := by
    have hE := (exists_edge_of_homotopyCategory_hom iso.hom).choose.tgt_eq
    have hδ : A.δ 0 (SSet.yonedaEquiv f) = edgeTarget f := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const]
    rw [← hδ, Equiv.apply_symm_apply]
    exact hE
  let sq : (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ Q :=
    (f ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ uncurry e
  have hconst_uncurry (v : ((ihom A).obj Q) _⦋0⦌) :
      uncurry (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ (ihom A).obj Q) =
        fst A (Δ[0] : SSet.{u + 2}) ≫ (functionSpaceVertexEquiv A Q).symm v := by
    have h0' : (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ (ihom A).obj Q) =
        functionSpaceDiagramPoint ((functionSpaceVertexEquiv A Q).symm v) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      change v = functionSpaceVertexEquiv A Q ((functionSpaceVertexEquiv A Q).symm v)
      exact (Equiv.apply_symm_apply _ v).symm
    rw [h0']
    simpa only [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u + 2}) ⟶ Δ[0]) = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
        ((functionSpaceVertexEquiv A Q).symm v) (Δ[0] : SSet.{u + 2})
  have htop : SSet.ι₀ ≫ sq =
      f ≫ ((functionSpaceVertexEquiv A Q).symm (edgeSource e)) := by
    have h0 : SSet.ι₀ ≫ (f ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) =
        lift f (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀_fst]
      · simp [SSet.ι₀_snd, SSet.comp_const]
    rw [← Category.assoc, h0]
    have h1 : lift f (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (f ▷ (Δ[0] : SSet.{u + 2}))) ≫ (A ◁ (stdSimplex.δ (1 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [h1, Category.assoc, ← uncurry_natural_left]
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (edgeSource e) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [hsrc, hconst_uncurry, Category.assoc, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]
  have hbot : SSet.ι₁ ≫ sq =
      f ≫ ((functionSpaceVertexEquiv A Q).symm (edgeTarget e)) := by
    have h0 : SSet.ι₁ ≫ (f ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) =
        lift f (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁_fst]
      · simp [SSet.ι₁_snd, SSet.comp_const]
    rw [← Category.assoc, h0]
    have h1 : lift f (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (f ▷ (Δ[0] : SSet.{u + 2}))) ≫ (A ◁ (stdSimplex.δ (0 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [h1, Category.assoc, ← uncurry_natural_left]
    have htgt : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (edgeTarget e) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [htgt, hconst_uncurry, Category.assoc, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]
  have hleft : leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ sq = e ≫ evalAtVertex x Q := by
    rw [comp_evalAtVertex]
    dsimp only [sq]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [leftCylinderEndpoint, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst,
        SSet.const_comp]
      exact congrArg SSet.const hf_src
    · simp [leftCylinderEndpoint]
  have hright : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ sq = e ≫ evalAtVertex y Q := by
    rw [comp_evalAtVertex]
    dsimp only [sq]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [leftCylinderEndpoint, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst,
        SSet.const_comp]
      exact congrArg SSet.const hf_tgt
    · simp [leftCylinderEndpoint]
  have hTopIso : IsEquivalenceEdge (SSet.ι₀ ≫ sq) :=
    htop ▸ isEquivalenceEdge_of_comp_functor hf_iso _
  have hBotIso : IsEquivalenceEdge (SSet.ι₁ ≫ sq) :=
    hbot ▸ isEquivalenceEdge_of_comp_functor hf_iso _
  let τ₁ := UniversalToposSheafMorphisms.cubeUpperTriangle.{u + 2} ≫ sq
  let τ₂ := UniversalToposSheafMorphisms.cubeLowerTriangle.{u + 2} ≫ sq
  have hDiagEq : stdSimplex.δ (1 : Fin 3) ≫ τ₁ = stdSimplex.δ (1 : Fin 3) ≫ τ₂ :=
    (Category.assoc _ _ sq).symm.trans
      ((congrArg (· ≫ sq) cubeTriangle_diag_local).trans (Category.assoc _ _ sq))
  have hτ₁_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ₁ = SSet.ι₀ ≫ sq := by
    dsimp only [τ₁]; rw [← Category.assoc, cubeUpperTriangle_δ₂_local]
  have hτ₁_δ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ₁ = leftCylinderEndpoint 1 Δ[1] ≫ sq := by
    dsimp only [τ₁]; rw [← Category.assoc, cubeUpperTriangle_δ₀_local]
  have hτ₂_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ₂ = leftCylinderEndpoint 0 Δ[1] ≫ sq := by
    dsimp only [τ₂]; rw [← Category.assoc, cubeLowerTriangle_δ₂_local]
  have hτ₂_δ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ₂ = SSet.ι₁ ≫ sq := by
    dsimp only [τ₂]; rw [← Category.assoc, cubeLowerTriangle_δ₀_local]
  have hTwoOfThree : ∀ (σ : (Δ[2] : SSet.{u + 2}) ⟶ Q),
      (IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) →
       IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) →
       IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σ)) ∧
      (IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ σ) →
       IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) →
       IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ)) := by
    intro σ
    let s := SSet.yonedaEquiv σ
    have hs₂ : Q.δ 0 (Q.δ 2 s) = Q.δ 1 (Q.δ 0 s) :=
      ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_δ Q (show (0 : Fin 2) ≤ 1 by decide)) s
    let e₂ := SSet.Edge.mk (Q.δ 2 s) rfl hs₂
    let e₀ := SSet.Edge.mk (Q.δ 0 s) rfl rfl
    let e₁ := SSet.Edge.mk (Q.δ 1 s)
      (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_δ Q (show (1 : Fin 2) ≤ 1 by decide)) s).symm
      (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_δ_self (i := (0 : Fin 2)) Q) s).symm
    have hcomp : SSet.Edge.CompStruct e₂ e₀ e₁ := ⟨s, rfl, rfl, rfl⟩
    have hHom := SSet.HomotopyCategory.homMk_comp_homMk hcomp
    have hδ (i : Fin 3) : (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ i ≫ σ))).edge = Q.δ i s :=
      stdSimplex.yonedaEquiv_δ_comp σ i
    constructor
    · intro h2 h0
      have : IsIso (SSet.HomotopyCategory.homMk e₂) :=
        isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ))) e₂ (hδ 2) h2
      have : IsIso (SSet.HomotopyCategory.homMk e₀) :=
        isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ σ))) e₀ (hδ 0) h0
      have : IsIso (SSet.HomotopyCategory.homMk e₁) := by rw [← hHom]; infer_instance
      exact isIso_homMk_of_edge_eq e₁ _ (hδ 1).symm this
    · intro h1 h0
      have : IsIso (SSet.HomotopyCategory.homMk e₁) :=
        isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ σ))) e₁ (hδ 1) h1
      have : IsIso (SSet.HomotopyCategory.homMk e₀) :=
        isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ σ))) e₀ (hδ 0) h0
      have : IsIso (SSet.HomotopyCategory.homMk e₂ ≫ SSet.HomotopyCategory.homMk e₀) := by
        rw [hHom]; infer_instance
      have : IsIso (SSet.HomotopyCategory.homMk e₂) :=
        IsIso.of_isIso_comp_right (SSet.HomotopyCategory.homMk e₂) (SSet.HomotopyCategory.homMk e₀)
      exact isIso_homMk_of_edge_eq e₂ _ (hδ 2).symm this
  have hDiag : IsEquivalenceEdge (stdSimplex.δ (1 : Fin 3) ≫ τ₁) :=
    (hTwoOfThree τ₁).1 (hτ₁_δ₂.symm ▸ hTopIso) (hτ₁_δ₀.symm ▸ hright.symm ▸ hy)
  have hL : IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ τ₂) :=
    (hTwoOfThree τ₂).2 (hDiagEq ▸ hDiag) (hτ₂_δ₀.symm ▸ hBotIso)
  rwa [hτ₂_δ₂, hleft] at hL

private theorem exists_isFinal_of_admitsFiniteColimits_op_local {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) :
    ∃ c₀ : C _⦋0⦌, LeanFormalizations.Quasicategories.IsFinal C c₀ := by
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨x, hx⟩ := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C.op).1 hC).1
  refine ⟨SSet.opObjEquiv x, ?_⟩
  change LeanFormalizations.Quasicategories.IsFinal C.op.op (SSet.opObjEquiv.symm x) at hx
  let e := (SSet.opFunctorCompOpFunctorIso.app C).symm
  intro n f hf
  have hf' : (f ≫ e.hom).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex n) =
      SSet.opObjEquiv.symm x := by
    change e.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = _
    rw [hf]
    change SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (SSet.opObjEquiv x)) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨g, hg⟩ := hx n (f ≫ e.hom) hf'
  refine ⟨g ≫ e.inv, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Every vertex `v` of `LTop.{u}` is isomorphic in `LTop.{u}.HomotopyCategory` to
`(etaleSliceFunctor hX)(1_X)` for `X = (catInfinity.vertexEquiv v.1).1` and a final object `1_X`
of `X`. -/
theorem exists_etaleSliceFunctor_iso_of_mem_LTop (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
      (t : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op _⦋0⦌),
      Nonempty (SSet.HomotopyCategory.mk v ≅
        SSet.HomotopyCategory.mk ((etaleSliceFunctor hX).app (op ⦋0⦌) t)) := by
  let X : SSet.{u + 1} := (catInfinity.vertexEquiv v.1).1
  have hX : IsInfinityTopos.{u, u + 1} X := isInfinityTopos_of_mem_LTop v
  have : X.Quasicategory := hX.quasicategory
  obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op_local hX.admitsFiniteColimits_op
  let t' : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op _⦋0⦌ :=
    EtaleSliceFunctor.sliceBaseOpVertex t
  refine ⟨X, hX, t', ?_⟩
  have hEtIso := EtaleSliceFunctor.etaleSliceFunctor_at_final_isIso hX ht
  let eEt := EtaleSliceFunctor.undercategoryVertexEdge (EtaleSliceFunctor.etaleVertex hX)
    ((EtaleSliceFunctor.etaleSliceFunctor hX).app (op ⦋0⦌) t')
  have heEt_tgt :
      (EtaleSliceFunctor.sliceClassifier hX).app (op ⦋0⦌) t' =
        (simplicialUndercategoryProjection _).app (op ⦋0⦌)
          ((EtaleSliceFunctor.etaleSliceFunctor hX).app (op ⦋0⦌) t') :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (EtaleSliceFunctor.etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) t').symm
  let isoEt : SSet.HomotopyCategory.mk (EtaleSliceFunctor.etaleVertex hX) ≅
      SSet.HomotopyCategory.mk ((EtaleSliceFunctor.sliceClassifier hX).app (op ⦋0⦌) t') :=
    asIso (SSet.HomotopyCategory.homMk eEt) ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk heEt_tgt.symm)
  have hvEq : EtaleSliceFunctor.lTopEt.{u}.ι.app (op ⦋0⦌) (EtaleSliceFunctor.etaleVertex hX) = v := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.injective
    exact (vertexEquiv_lTopVertex (LTopStrict.of hX)).trans (Subtype.ext rfl)
  let iso1 : SSet.HomotopyCategory.mk v ≅
      SSet.HomotopyCategory.mk
        ((EtaleSliceFunctor.sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι).app (op ⦋0⦌) t') :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hvEq.symm) ≪≫
      (SSet.mapHomotopyCategory EtaleSliceFunctor.lTopEt.{u}.ι).mapIso isoEt
  have hHom : AreHomotopic (EtaleSliceFunctor.sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι)
      (etaleSliceFunctor hX) := by
    refine areHomotopic_etaleSliceFunctor hX ?_
    have hCl := (EtaleSliceFunctor.classifiesCartesianFibration_sliceClassifier hX).classifiesLarge
    simpa only [Category.assoc] using hCl
  obtain ⟨iso2⟩ := hHom.nonempty_vertex_iso t'
  exact ⟨iso1 ≪≫ iso2⟩

/-- **Joint conservativity of raw restrictions `r_X`.** An edge in `Fun(LTop.{u}, spaces.{u + 1})`
is an equivalence if and only if its raw restriction along `etaleSliceFunctor hX` is an equivalence
for every ∞-topos `X`. -/
theorem isEquivalenceEdge_lTopPresheaves_iff_rawRestrictions
    (e : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}) :
    IsEquivalenceEdge e ↔
      ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
        IsEquivalenceEdge (e ≫ lTopRawRestriction.{u} hX) := by
  constructor
  · intro he X hX
    let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
    exact isEquivalenceEdge_of_comp_functor he (lTopRawRestriction.{u} hX)
  · intro hAll
    rw [IsEquivalenceEdge, LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
    intro v
    obtain ⟨X, hX, t, ⟨iso⟩⟩ := exists_etaleSliceFunctor_iso_of_mem_LTop v
    let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
    have ht : IsEquivalenceEdge (e ≫ evalAtVertex ((etaleSliceFunctor hX).app (op ⦋0⦌) t) spaces.{u + 1}) := by
      have h1 := isEquivalenceEdge_of_comp_functor (hAll X hX) (evalAtVertex t spaces.{u + 1})
      rwa [Category.assoc, pre_comp_evalAtVertex_local] at h1
    have hv : IsEquivalenceEdge (e ≫ evalAtVertex v spaces.{u + 1}) :=
      isEquivalenceEdge_evalAtVertex_of_iso e iso ht
    have hmap : (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ evalAtVertex v spaces.{u + 1}))).edge =
        ((SSet.Edge.mk' (SSet.yonedaEquiv e)).map
          (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} v)).edge := by
      rw [SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl
    exact isIso_homMk_of_edge_eq _ _ hmap hv

/-- **HTT Lemma 6.3.5.21 (joint conservativity, unconditional).** An edge in `lTopSheaves.{u}`
is an equivalence if and only if its restriction `e ≫ lTopSheafRestriction hX` is an equivalence
in `largeSheaves.{u} X` for every ∞-topos `X`. -/
theorem isEquivalenceEdge_lTopSheaves_iff_restrictions
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    IsEquivalenceEdge e ↔
      ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
        IsEquivalenceEdge (e ≫ lTopSheafRestriction.{u} hX) := by
  have h1 : IsEquivalenceEdge e ↔ IsEquivalenceEdge (e ≫ lTopSheaves.{u}.ι) := by
    unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop at e ⊢
    exact isEquivalenceEdge_iff_comp_fullSubcategory_ι _ e
  rw [h1, isEquivalenceEdge_lTopPresheaves_iff_rawRestrictions]
  refine forall_congr' fun X ↦ forall_congr' fun hX ↦ ?_
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h2 : IsEquivalenceEdge (e ≫ lTopSheafRestriction.{u} hX) ↔
      IsEquivalenceEdge ((e ≫ lTopSheafRestriction.{u} hX) ≫ (largeSheaves.{u} X).ι) := by
    unfold largeSheaves
    exact isEquivalenceEdge_iff_comp_fullSubcategory_ι _ (e ≫ lTopSheafRestriction.{u} hX)
  rw [h2, Category.assoc e (lTopSheafRestriction.{u} hX), lTopSheafRestriction_ι hX, ← Category.assoc]

/-! ### Section 3: Representable-chart descent and generator inversion by `λ_X = ℓ_X r_X` -/

private theorem isCartesianEdge_arrowTarget_postcomp_leftExact {C D : SSet.{u + 2}}
    [C.Quasicategory] [D.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {F : C ⟶ D} (hF : IsLeftExact F)
    {e : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj C}
    (he : IsCartesianEdge (arrowEndpoint C 1) e) :
    IsCartesianEdge (arrowEndpoint D 1) (e ≫ (ihom (Δ[1] : SSet.{u + 2})).map F) := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram] at he ⊢
  have hsq : arrowCoherentSquare (e ≫ (ihom (Δ[1] : SSet.{u + 2})).map F) =
      arrowCoherentSquare e ≫ F := by
    simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
  rw [hsq]
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hC F).1 hF (Λ[2, 2] : SSet.{u + 2}) _ he

private theorem isCartesianTransformation_postcomp_leftExact {K C D : SSet.{u + 2}}
    [C.Quasicategory] [D.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {F : C ⟶ D} (hF : IsLeftExact F)
    {β : K ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj C} (hβ : IsCartesianTransformation β) :
    IsCartesianTransformation (β ≫ (ihom (Δ[1] : SSet.{u + 2})).map F) := by
  rw [isCartesianTransformation_iff_cartesianEdges] at hβ ⊢
  intro e
  rw [← Category.assoc]
  exact isCartesianEdge_arrowTarget_postcomp_leftExact hC hF (hβ e)

private theorem arrowVertexEquiv_postcomp {C D : SSet.{u + 2}} (F : C ⟶ D)
    (v : ((ihom (Δ[1] : SSet.{u + 2})).obj C) _⦋0⦌) :
    arrowVertexEquiv D (((ihom (Δ[1] : SSet.{u + 2})).map F).app (op ⦋0⦌) v) =
      arrowVertexEquiv C v ≫ F := by
  have h1 : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 2})).obj D)).symm
      (((ihom (Δ[1] : SSet.{u + 2})).map F).app (op ⦋0⦌) v) =
      (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 2})).obj C)).symm v ≫
        (ihom (Δ[1] : SSet.{u + 2})).map F := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    have hcomp : SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 2})).obj D)
        ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 2})).obj C)).symm v ≫
          (ihom (Δ[1] : SSet.{u + 2})).map F) =
        ((ihom (Δ[1] : SSet.{u + 2})).map F).app (op ⦋0⦌)
          (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm v)) := rfl
    rw [hcomp, Equiv.apply_symm_apply]
  change uncurry' ((SSet.unitHomEquiv _).symm
      (((ihom (Δ[1] : SSet.{u + 2})).map F).app (op ⦋0⦌) v)) =
    uncurry' ((SSet.unitHomEquiv _).symm v) ≫ F
  rw [h1]
  change (ρ_ (Δ[1] : SSet.{u + 2})).inv ≫ uncurry (_ ≫ (ihom Δ[1]).map F) =
    ((ρ_ (Δ[1] : SSet.{u + 2})).inv ≫ uncurry _) ≫ F
  rw [uncurry_natural_right, Category.assoc]

private theorem edgeTarget_arrowVertexEquiv {C : SSet.{u + 2}}
    (u : (Δ[1] : SSet.{u + 2}) ⟶ C) :
    (SSet.const ((arrowVertexEquiv C).symm u) :
        (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj C) ≫
      arrowEndpoint C 1 =
      (SSet.const (edgeTarget u) : (Δ[0] : SSet.{u + 2}) ⟶ C) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have h2 : (SSet.unitHomEquiv _).symm ((arrowVertexEquiv C).symm u) = curry' u := by
    change (SSet.unitHomEquiv _).symm (SSet.unitHomEquiv _ (curry' u)) = curry' u
    exact Equiv.symm_apply_apply _ _
  have h3 : (SSet.unitHomEquiv _).symm ((arrowVertexEquiv C).symm u) ≫ arrowEndpoint C 1 =
      (SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
        stdSimplex.δ (0 : Fin 2) ≫ u := by
    rw [h2, curry', curry_arrowEndpoint]
    have hEq : leftCylinderEndpoint 1 (𝟙_ SSet.{u + 2}) ≫ (ρ_ (Δ[1] : SSet.{u + 2})).hom =
        (SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
          stdSimplex.δ (0 : Fin 2) := by
      ext d s
      apply stdSimplex.ext; intro i; rfl
    rw [← Category.assoc, hEq, Category.assoc]
  have h4 := congrArg (SSet.unitHomEquiv C) h3
  have hL : SSet.unitHomEquiv C
      ((SSet.unitHomEquiv _).symm ((arrowVertexEquiv C).symm u) ≫ arrowEndpoint C 1) =
      (arrowEndpoint C 1).app (op ⦋0⦌) ((arrowVertexEquiv C).symm u) := by
    change (arrowEndpoint C 1).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm ((arrowVertexEquiv C).symm u))) = _
    rw [Equiv.apply_symm_apply]
  have hR : SSet.unitHomEquiv C
      ((SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
        stdSimplex.δ (0 : Fin 2) ≫ u) = edgeTarget u := by
    change (stdSimplex.δ (0 : Fin 2) ≫ u).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm (stdSimplex.obj₀Equiv.symm 0))) = _
    rw [Equiv.apply_symm_apply]
    change u.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    congr 1
  exact hL.symm.trans (h4.trans hR)

/-- **Representable-chart descent for `ℓ_X` (unconditional).**
Let `X` be an ∞-topos in universe `u` and let `u : A ⟶ B` be an edge in `printedPresheaves X`.
If every pullback of `u` along a representable chart `y_X(V) ⟶ B` is inverted by
`ℓ_X = lTopLocalSheafifier hX`, then `u` itself is inverted by `ℓ_X`. -/
theorem isEquivalenceEdge_lTopLocalSheafifier_of_representablePullbacks {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    (u : (Δ[1] : SSet.{u + 2}) ⟶ printedPresheaves X)
    (hCharts :
      ∀ (V : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌)
        (F : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (printedPresheaves X)),
        IsLimitDiagram (arrowCoherentSquare F) →
        arrowVertexEquiv (printedPresheaves X)
            (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = u →
        edgeSource (F ≫ arrowEndpoint (printedPresheaves X) 1) =
            (printedYonedaEmbedding X).app (op ⦋0⦌) V →
        IsEquivalenceEdge
          (arrowVertexEquiv (printedPresheaves X)
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ≫
            lTopLocalSheafifier.{u} hX)) :
    IsEquivalenceEdge (u ≫ lTopLocalSheafifier.{u} hX) := by
  let : X.Quasicategory := hX.quasicategory
  let P := printedPresheaves X
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let B : P _⦋0⦌ := edgeTarget u
  let K : SSet.{u + 2} := printedYonedaDensityIndex X B
  let : FunctorToTypes.Small.{u + 1} K := printedYonedaDensityIndex_degreewiseSmall X B
  let d : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ P := printedYonedaDensityCone X B
  have hd : IsColimitDiagram d := isColimitDiagram_printedYonedaDensityCone X B
  have hP_pb : IsCartesianFibration (arrowEndpoint P 1) :=
    presheaves_arrowTarget_isCartesianFibration X
  have hP_fin : AdmitsFiniteColimits P.op :=
    (isInfinityTopos_of_iso_presheaves (C := X) (Iso.refl _)).admitsFiniteColimits_op
  have hf_tgt : (SSet.const ((arrowVertexEquiv P).symm u) :
        (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P) ≫ arrowEndpoint P 1 =
      simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ≫ d := by
    rw [edgeTarget_arrowVertexEquiv u]
    exact (printedYonedaDensityCone_apex X B).symm
  obtain ⟨β, hβ_cart, hβ_tgt, hβ_apex⟩ :=
    exists_isCartesianTransformation_of_apex hP_pb d
      (SSet.const ((arrowVertexEquiv P).symm u)) hf_tgt
  let ℓ := lTopLocalSheafifier.{u} hX
  let β' : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶
      (ihom (Δ[1] : SSet.{u + 2})).obj (largeSheaves.{u} X : SSet.{u + 2}) :=
    β ≫ (ihom (Δ[1] : SSet.{u + 2})).map ℓ
  have hβ'_cart : IsCartesianTransformation β' :=
    isCartesianTransformation_postcomp_leftExact hP_fin (isLeftExact_lTopLocalSheafifier hX) hβ_cart
  have hβ'_tgt : IsColimitDiagram (β' ≫ arrowEndpoint (largeSheaves.{u} X : SSet.{u + 2}) 1) := by
    have hEq : β' ≫ arrowEndpoint (largeSheaves.{u} X : SSet.{u + 2}) 1 = d ≫ ℓ := by
      dsimp only [β']
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
        ← Category.assoc, hβ_tgt]
    rw [hEq]
    exact @preservesSmallColimits_lTopLocalSheafifier.{u} X hX K
      (printedYonedaDensityIndex_degreewiseSmall X B) d hd
  have hTopos : IsInfinityTopos.{u + 1, u + 2} (largeSheaves.{u} X : SSet.{u + 2}) :=
    isInfinityTopos_largeSheaves hX
  have hUniv : HasUniversalColimitsOfShape K (largeSheaves.{u} X : SSet.{u + 2}) :=
    @InfinityToposIsSemitopos.hasSmallUniversalColimits_of_isInfinityTopos.{u + 1, u + 2} _ hTopos K
      (printedYonedaDensityIndex_degreewiseSmall X B)
  have hColim : ∀ p : K ⟶ (largeSheaves.{u} X : SSet.{u + 2}), ∃ c, IsInfinityColimit p c := by
    intro p
    obtain ⟨c, hc, hcol⟩ := hTopos.admitsSmallColimits p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hVert : ∀ k : K _⦋0⦌,
      IsEquivalenceEdge (arrowVertexEquiv (largeSheaves.{u} X : SSet.{u + 2})
        ((simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ≫ β').app (op ⦋0⦌) k)) := by
    intro k
    let rad : (Δ[1] : SSet.{u + 2}) ⟶ simplicialJoin K (Δ[0] : SSet.{u + 2}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u + 2}))
    let F : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P := rad ≫ β
    have hF_pb : IsLimitDiagram (arrowCoherentSquare F) := hβ_cart rad
    have hrad0 : stdSimplex.δ (0 : Fin 2) ≫ rad = simplicialJoinInr K (Δ[0] : SSet.{u + 2}) := by
      dsimp only [rad]
      rw [← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
          CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i; rfl
      rw [h0, simplicialJoinInr_naturality, Category.id_comp]
    have hrad1 : stdSimplex.δ (1 : Fin 2) ≫ rad =
        SSet.const k ≫ simplicialJoinInl K (Δ[0] : SSet.{u + 2}) := by
      dsimp only [rad]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
          CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i; rfl
      rw [h1, simplicialJoinInl_naturality]
    have hF0 : arrowVertexEquiv P (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = u := by
      dsimp only [F]
      rw [← Category.assoc, hrad0, hβ_apex, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    let V : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌ :=
      (PointwiseKanExtension.linkProjection (printedYonedaEmbedding X)
        (SSet.const B : (Δ[0] : SSet.{u + 2}) ⟶ P)).app (op ⦋0⦌) k
    have hF_src : edgeSource (F ≫ arrowEndpoint P 1) =
        (printedYonedaEmbedding X).app (op ⦋0⦌) V := by
      have hEdge : F ≫ arrowEndpoint P 1 = rad ≫ d := by
        dsimp only [F]; rw [Category.assoc, hβ_tgt]
      rw [hEdge]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ rad ≫ d =
          SSet.const ((printedYonedaEmbedding X).app (op ⦋0⦌) V) := by
        rw [← Category.assoc, hrad1, Category.assoc]
        change SSet.const k ≫ simplicialRightConeDiagram.app K ≫ printedYonedaDensityCone X B = _
        rw [printedYonedaDensityCone_diagram X B, SSet.const_comp]
        rfl
      have hSrc := congrArg SSet.yonedaEquiv h0
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        SSet.yonedaEquiv_const] at hSrc
      exact hSrc
    have hChart := hCharts V F hF_pb hF0 hF_src
    have hF1 : arrowVertexEquiv (largeSheaves.{u} X : SSet.{u + 2})
        ((simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ≫ β').app (op ⦋0⦌) k) =
        arrowVertexEquiv P (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ≫ ℓ := by
      dsimp only [β', F]
      rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), hrad1, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const, ← arrowVertexEquiv_postcomp ℓ]
      rfl
    rwa [hF1]
  have hApex := isEquivalenceEdge_apex_of_isCartesianTransformation hUniv hColim hβ'_cart hβ'_tgt hVert
  have hEqApex : arrowVertexEquiv (largeSheaves.{u} X : SSet.{u + 2})
      (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ≫ β')) = u ≫ ℓ := by
    dsimp only [β']
    rw [← Category.assoc, hβ_apex, SSet.const_comp, SSet.yonedaEquiv_const,
      arrowVertexEquiv_postcomp ℓ, Equiv.apply_symm_apply]
  rwa [hEqApex] at hApex

/-- Two Cartesian edges for `arrowEndpoint C 1` covering the same base edge with the same target
arrow have isomorphic source arrows, so their source arrows are equivalences together. -/
private theorem isEquivalenceEdge_source_iff_of_two_pullbacks {C : SSet.{u + 2}} [C.Quasicategory]
    {F₁ F₂ : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj C}
    (h₁ : IsLimitDiagram (arrowCoherentSquare F₁))
    (h₂ : IsLimitDiagram (arrowCoherentSquare F₂))
    (hBase : F₁ ≫ arrowEndpoint C 1 = F₂ ≫ arrowEndpoint C 1)
    (hTgt : stdSimplex.δ (0 : Fin 2) ≫ F₁ = stdSimplex.δ (0 : Fin 2) ≫ F₂) :
    IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₁))) ↔
      IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₂))) := by
  let A := (ihom (Δ[1] : SSet.{u + 2})).obj C
  let : A.Quasicategory := functorSimplicialSet_quasicategory Δ[1] C
  let p := arrowEndpoint C 1
  let : InnerFibration p := arrowTarget_innerFibration
  have hc₁ : IsCartesianEdge p F₁ := (isCartesianEdge_arrowTarget_iff_isLimitDiagram F₁).2 h₁
  have hc₂ : IsCartesianEdge p F₂ := (isCartesianEdge_arrowTarget_iff_isLimitDiagram F₂).2 h₂
  -- Lift the `Λ[2, 2]` horn `(δ₁ = F₁, δ₀ = F₂)` over the degenerate 2-simplex `σ₀ (F₁ ≫ p)`.
  let d : (Λ[2, 2] : SSet.{u + 2}) ⟶ A := SSet.horn₂₂.isPushout.desc F₁ F₂ hTgt
  let c : (Δ[2] : SSet.{u + 2}) ⟶ C := stdSimplex.σ (0 : Fin 2) ≫ (F₁ ≫ p)
  have hδ₁c : stdSimplex.δ (1 : Fin 3) ≫ c = F₁ ≫ p := by
    dsimp only [c]
    rw [← Category.assoc]
    have h : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        𝟙 Δ[1] := by
      exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
        (stdSimplex_hom_eq_id_local _ (by decide))
    rw [h, Category.id_comp]
  have hδ₀c : stdSimplex.δ (0 : Fin 3) ≫ c = F₂ ≫ p := by
    dsimp only [c]
    rw [← Category.assoc]
    have h : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        𝟙 Δ[1] := by
      exact (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
        (stdSimplex_hom_eq_id_local _ (by decide))
    rw [h, Category.id_comp, hBase]
  have hSq : CommSq d (horn 2 (Fin.last 2)).ι p c := by
    refine ⟨SSet.horn₂₂.isPushout.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inl_desc]
      have hι : SSet.horn₂₂.ι₀₂ ≫ (horn 2 (Fin.last 2)).ι = stdSimplex.δ (1 : Fin 3) := by
        ext d' s; apply stdSimplex.ext; intro i; rfl
      rw [← Category.assoc, hι, hδ₁c]
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inr_desc]
      have hι : SSet.horn₂₂.ι₁₂ ≫ (horn 2 (Fin.last 2)).ι = stdSimplex.δ (0 : Fin 3) := by
        ext d' s; apply stdSimplex.ext; intro i; rfl
      rw [← Category.assoc, hι, hδ₀c]
  have hFinal : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 0 ≫ d = F₂ := by
    have hEq : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 0 = SSet.horn₂₂.ι₁₂ := by
      apply (cancel_mono (horn 2 (Fin.last 2)).ι).1
      refine (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion 0).trans ?_
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hEq, SSet.horn₂₂.isPushout.inr_desc]
  obtain ⟨⟨τ, hτ_horn, hτ_base⟩⟩ :=
    ((isCartesianEdge_iff_hasLift_lastOuterHorn p F₂).1 hc₂ 0 hSq hFinal).exists_lift
  let s := SSet.yonedaEquiv τ
  have hδ₁τ : A.δ 1 s = SSet.yonedaEquiv F₁ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hι : SSet.horn₂₂.ι₀₂ ≫ (horn 2 (Fin.last 2)).ι = stdSimplex.δ (1 : Fin 3) := by
      ext d' x; apply stdSimplex.ext; intro i; rfl
    rw [← hι, Category.assoc, hτ_horn, SSet.horn₂₂.isPushout.inl_desc]
  have hδ₀τ : A.δ 0 s = SSet.yonedaEquiv F₂ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hι : SSet.horn₂₂.ι₁₂ ≫ (horn 2 (Fin.last 2)).ι = stdSimplex.δ (0 : Fin 3) := by
      ext d' x; apply stdSimplex.ext; intro i; rfl
    rw [← hι, Category.assoc, hτ_horn, SSet.horn₂₂.isPushout.inr_desc]
  have hs₂ : A.δ 0 (A.δ 2 s) = A.δ 1 (A.δ 0 s) :=
    ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ A (show (0 : Fin 2) ≤ 1 by decide)) s
  let e₂ := SSet.Edge.mk (A.δ 2 s) rfl hs₂
  let e₀ := SSet.Edge.mk (A.δ 0 s) rfl rfl
  let e₁ := SSet.Edge.mk (A.δ 1 s)
    (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ A (show (1 : Fin 2) ≤ 1 by decide)) s).symm
    (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ_self (i := (0 : Fin 2)) A) s).symm
  have hcomp : SSet.Edge.CompStruct e₂ e₀ e₁ := ⟨s, rfl, rfl, rfl⟩
  have hHom := SSet.HomotopyCategory.homMk_comp_homMk hcomp
  have hc₀_hom : SliceClassification.IsCartesianHom p (SSet.HomotopyCategory.homMk e₀) :=
    (SliceClassification.isCartesianHom_homMk_iff (p := p) e₀).2 (by
      change IsCartesianEdge p (SSet.yonedaEquiv.symm (A.δ 0 s))
      rw [hδ₀τ, Equiv.symm_apply_apply]; exact hc₂)
  have hc₁_hom : SliceClassification.IsCartesianHom p (SSet.HomotopyCategory.homMk e₁) :=
    (SliceClassification.isCartesianHom_homMk_iff (p := p) e₁).2 (by
      change IsCartesianEdge p (SSet.yonedaEquiv.symm (A.δ 1 s))
      rw [hδ₁τ, Equiv.symm_apply_apply]; exact hc₁)
  have hc₂_hom : SliceClassification.IsCartesianHom p (SSet.HomotopyCategory.homMk e₂) :=
    (hc₀_hom.comp_iff).1 (hHom ▸ hc₁_hom)
  have hδ₂p : stdSimplex.δ (2 : Fin 3) ≫ τ ≫ p = SSet.const (edgeSource (F₁ ≫ p)) := by
    rw [hτ_base, ← Category.assoc]
    have h : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      (Functor.map_comp stdSimplex.{u + 2} _ _).symm.trans
        (stdSimplex_hom_eq_const_local _ 0 (by decide))
    rw [h, SSet.const_comp]
  have hpIso : IsIso ((SSet.mapHomotopyCategory p).map (SSet.HomotopyCategory.homMk e₂)) := by
    have hConstIso : IsEquivalenceEdge (SSet.const (edgeSource (F₁ ≫ p)) : (Δ[1] : SSet.{u + 2}) ⟶ C) :=
      UniversalToposSheafMorphisms.isEquivalenceEdge_const _
    have hMapEdge : (e₂.map p).edge =
        (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const (edgeSource (F₁ ≫ p)) :
          (Δ[1] : SSet.{u + 2}) ⟶ C))).edge := by
      rw [SSet.Edge.mk'_edge, ← hδ₂p, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
      exact ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (2 : Fin 3)).op) s
    exact isIso_homMk_of_edge_eq _ (e₂.map p) hMapEdge.symm hConstIso
  have he₂Iso : IsIso (SSet.HomotopyCategory.homMk e₂) := hc₂_hom.isIso hpIso
  have hSrc1 : A.δ 1 (A.δ 2 s) = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₁) := by
    rw [stdSimplex.yonedaEquiv_δ_comp, ← hδ₁τ]
    exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ A (show (1 : Fin 2) ≤ 1 by decide)) s
  have hSrc2 : A.δ 1 (A.δ 0 s) = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₂) := by
    rw [stdSimplex.yonedaEquiv_δ_comp, ← hδ₀τ]
  let iso : SSet.HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₁)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₂)) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hSrc1.symm) ≪≫
      asIso (SSet.HomotopyCategory.homMk e₂) ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hSrc2)
  have hHomot : AreHomotopic (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₁)))
      (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₂))) := by
    have hvEq (v : A _⦋0⦌) :
        (functorSimplicialSetVertexEquiv (Δ[1] : SSet.{u + 2}) C).symm (arrowVertexEquiv C v) = v := by
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      apply (SSet.unitHomEquiv A).symm.injective
      change curry' (uncurry' ((SSet.unitHomEquiv A).symm v)) = (SSet.unitHomEquiv A).symm v
      exact curry'_uncurry' _
    exact ⟨by rw [hvEq, hvEq]; exact iso⟩
  exact isEquivalenceEdge_iff_of_areHomotopic hHomot

/-- **Slice-pullback colimit chart interface (remaining input for the alternative assembly).**
A generator arrow `g : A₀ ⟶ B₀` in `Fun(LTop.{u}, spaces.{u + 1})` satisfies
`HasSlicePullbackColimitCharts g` if it is presented as the apex edge of an outer cone
`Γ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ lTopPresheaves.{u}` on a `u`-small shape `K` whose inner cone is a colimit
diagram, such that for every ∞-topos `X`, every representable chart
`c : y_X(V) ⟶ target(r_X g)`, and every Cartesian pullback `α` of `Γ ≫ r_X` along `c`, the
pulled-back outer cone is coherently equivalent (homotopic in `Fun(K ⋆ Δ⁰, printedPresheaves X)`)
to `w ≫ y_X` for a `u`-small colimit cone `w : K ⋆ Δ⁰ ⟶ U(X)`
(expressing `r_X y_C(χ_Y U_i) ×_B y_X(V) ≃ y_X(W_i)` coherently over `y_X(V)`).
Discharging this condition on `lTopSheafGenerators.{u}` requires a coherent Yoneda image of a
colimit cone for every indicated Cartesian pullback (related to `#4991` / HTT Remark 6.3.5.10 for
the lifted étale slice functor `Xᵒᵖ ⟶ (LTop^ét)_{X/}` over the base `X`, distinct from the bare
functor `etaleSliceFunctor hX : U(X)ᵒᵖ ⟶ LTop`, which is not fully faithful). -/
@[expose] def HasSlicePullbackColimitCharts (g : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}) :
    Prop :=
  ∃ (K : SSet.{u + 2}) (_ : FunctorToTypes.Small.{u} K)
    (Γ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ⟶
      lTopPresheaves.{u}),
    IsColimitDiagram
      (simplicialJoinInl (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ≫ Γ) ∧
    CechTruncation.apexEdge Γ = g ∧
    ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
      (V : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌)
      (c : (Δ[1] : SSet.{u + 2}) ⟶ printedPresheaves X),
      edgeSource c = (printedYonedaEmbedding X).app (op ⦋0⦌) V →
      edgeTarget c = edgeTarget (g ≫ lTopRawRestriction.{u} hX) →
      ∀ (α : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ⟶
        (ihom (Δ[1] : SSet.{u + 2})).obj (printedPresheaves X)),
        IsCartesianTransformation α →
        α ≫ arrowEndpoint (printedPresheaves X) 1 = Γ ≫ lTopRawRestriction.{u} hX →
        simplicialJoinInr (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ≫ α =
          SSet.const ((arrowVertexEquiv (printedPresheaves X)).symm c) →
        ∃ w : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X,
          IsColimitDiagram w ∧
          AreHomotopic
            (simplicialJoinBifunctor.map
              (simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
              α ≫ arrowEndpoint (printedPresheaves X) 0)
            (w ≫ printedYonedaEmbedding X)

/-- **Generator inversion by `λ_X = ℓ_X r_X`.**
Every generator `g` satisfying `HasSlicePullbackColimitCharts g` is inverted by
`lTopLocalComposite hX` for every ∞-topos `X`. -/
theorem isEquivalenceEdge_lTopLocalComposite_of_slicePullbackColimitCharts {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {g : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u}}
    (hg : HasSlicePullbackColimitCharts.{u} g) :
    IsEquivalenceEdge (g ≫ lTopLocalComposite.{u} hX) := by
  obtain ⟨K, hK, Γ, hΓ_inner, hΓ_apex, hSlicePb⟩ := hg
  let : FunctorToTypes.Small.{u} K := hK
  let : FunctorToTypes.Small.{u + 1} K := small_u_to_succ
  let P := printedPresheaves X
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : X.Quasicategory := hX.quasicategory
  let r := lTopRawRestriction.{u} hX
  let ℓ := lTopLocalSheafifier.{u} hX
  rw [lTopLocalComposite, ← Category.assoc]
  refine isEquivalenceEdge_lTopLocalSheafifier_of_representablePullbacks hX (g ≫ r) ?_
  intro V F hF_pb hF_tgt hF_src
  let c : (Δ[1] : SSet.{u + 2}) ⟶ P := F ≫ arrowEndpoint P 1
  have hc_tgt : edgeTarget c = edgeTarget (g ≫ r) := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ c = SSet.const (edgeTarget (g ≫ r)) := by
      dsimp only [c]
      rw [← Category.assoc]
      have hF0 : stdSimplex.δ (0 : Fin 2) ≫ F = SSet.const ((arrowVertexEquiv P).symm (g ≫ r)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, ← hF_tgt, Equiv.symm_apply_apply]
      rw [hF0, edgeTarget_arrowVertexEquiv (g ≫ r)]
    have h := congrArg SSet.yonedaEquiv h0
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h
    exact h
  have hApexTgt : simplicialJoinInr (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ≫
      (Γ ≫ r) = SSet.const (edgeTarget (g ≫ r)) := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ (g ≫ r) =
        simplicialJoinInr (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ≫ (Γ ≫ r) := by
      rw [← hΓ_apex, CechTruncation.apexEdge, Category.assoc, Category.assoc, ← Category.assoc]
      have h0' : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
          CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i; rfl
      rw [← Category.assoc, h0', ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, Category.assoc]
    rw [← h0]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  have hP_pb : IsCartesianFibration (arrowEndpoint P 1) :=
    presheaves_arrowTarget_isCartesianFibration X
  obtain ⟨α, hα_cart, hα_tgt, hα_apex⟩ := exists_isCartesianTransformation_of_apex hP_pb (Γ ≫ r)
    (SSet.const ((arrowVertexEquiv P).symm c)) (by
      rw [edgeTarget_arrowVertexEquiv c, hc_tgt, hApexTgt])
  obtain ⟨w, hw_colim, hw_hom⟩ := hSlicePb hX V c hF_src hc_tgt α hα_cart hα_tgt hα_apex
  let αInner : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P :=
    simplicialJoinInl (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ≫ α
  have hαInner_cart : IsCartesianTransformation αInner := fun e ↦ by
    dsimp only [αInner]; rw [← Category.assoc]; exact hα_cart _
  have hαInner_tgt : IsColimitDiagram (αInner ≫ arrowEndpoint P 1) := by
    dsimp only [αInner]
    rw [Category.assoc, hα_tgt, ← Category.assoc]
    exact preservesSmallColimits_lTopRawRestriction hX _ hΓ_inner
  have hP_colim : ∀ d : K ⟶ P, ∃ q, IsInfinityColimit d q := fun d ↦ by
    obtain ⟨q, hq, hcol⟩ := (exists_limitAndColimitDiagrams_presheaves d).2
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hP_univ : HasUniversalColimitsOfShape K P :=
    printedPresheaves_hasSmallUniversalColimits X K
  have hInnerColimP : IsColimitDiagram (αInner ≫ arrowEndpoint P 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hP_pb hP_colim).1
      hP_univ αInner hαInner_cart hαInner_tgt
  let Ψ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ⟶
      (largeSheaves.{u} X : SSet.{u + 2}) :=
    (α ≫ arrowEndpoint P 0) ≫ ℓ
  have hΨ_inner : IsColimitDiagram
      (simplicialJoinInl (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) ≫ Ψ) := by
    dsimp only [Ψ]
    rw [← Category.assoc, ← Category.assoc]
    exact preservesSmallColimits_lTopLocalSheafifier hX _ hInnerColimP
  have hΨ_outer : IsColimitDiagram
      (simplicialJoinBifunctor.map
        (simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ Ψ) := by
    have hHom1 : AreHomotopic
        (simplicialJoinBifunctor.map
          (simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ Ψ)
        (w ≫ smallToLargeSheaves.{u} X) := by
      dsimp only [Ψ]
      rw [← Category.assoc]
      exact (hw_hom.comp_right ℓ).trans
        (by rw [Category.assoc]; exact (areHomotopic_printedYoneda_lTopLocalSheafifier hX).comp_left w)
    refine (isColimitDiagram_iff_of_areHomotopic hHom1).2 ?_
    exact preservesSmallColimits_smallToLargeSheaves hX w hw_colim
  have hApexΨ : IsEquivalenceEdge (CechTruncation.apexEdge Ψ) :=
    CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram hΨ_inner hΨ_outer
  let apexIncl : (Δ[1] : SSet.{u + 2}) ⟶
      simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map
        (simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2}))
  let sα : (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ P := uncurry (apexIncl ≫ α)
  have hsα_pb : IsPullbackSquare sα :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare (apexIncl ≫ α)).1
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram (apexIncl ≫ α)).2 (hα_cart apexIncl))
  have hsα_swap_pb : IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ sα) :=
    (isPullbackSquare_swap sα).2 hsα_pb
  let G : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P :=
    curry ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ sα)
  have hG_pb : IsLimitDiagram (arrowCoherentSquare G) := by
    rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram,
      isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hsα_swap_pb
  have hG_base : G ≫ arrowEndpoint P 1 = c := by
    dsimp only [G, sα]
    rw [curry_arrowEndpoint, ← Category.assoc, ← ι₁_braiding_eq_leftCylinderEndpoint,
      Category.assoc SSet.ι₁, SymmetricCategory.symmetry, Category.comp_id]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ apexIncl =
        simplicialJoinInr (simplicialJoin K (Δ[0] : SSet.{u + 2})) (Δ[0] : SSet.{u + 2}) := by
      dsimp only [apexIncl]
      rw [← Category.assoc]
      have h0' : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
          CosimplicialObject.δ]
        congr 1; ext i : 3; fin_cases i; rfl
      rw [h0', simplicialJoinInr_naturality, Category.id_comp]
    have h1 : SSet.ι₁ = (ρ_ (Δ[1] : SSet.{u + 2})).inv ≫
        ((Δ[1] : SSet.{u + 2}) ◁ ((SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm
          (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ (0 : Fin 2))) := by
      ext d s <;> (apply stdSimplex.ext; intro i; rfl)
    rw [h1, Category.assoc, ← uncurry_natural_left, Category.assoc, ← Category.assoc (stdSimplex.δ 0),
      h0, hα_apex]
    have h2 : (SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
        (SSet.const ((arrowVertexEquiv P).symm c) :
          (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P) =
        curry' c := by
      apply (SSet.unitHomEquiv _).injective
      change ((SSet.const ((arrowVertexEquiv P).symm c) :
        (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
        (arrowVertexEquiv P).symm c
      rfl
    rw [h2]
    change uncurry' (curry' c) = c
    exact uncurry'_curry' c
  have hG_tgt : arrowVertexEquiv P (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G)) = g ≫ r := by
    have h1 : (SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
        stdSimplex.δ (0 : Fin 2) ≫ G = curry' (g ≫ r) := by
      apply uncurry_injective
      rw [uncurry_natural_left, curry', uncurry_curry]
      dsimp only [G]
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      have hbr : ((Δ[1] : SSet.{u + 2}) ◁
            ((SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
              stdSimplex.δ (0 : Fin 2))) ≫
          (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom =
          (ρ_ (Δ[1] : SSet.{u + 2})).hom ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) := by
        ext d s <;> (apply stdSimplex.ext; intro i; rfl)
      rw [← MonoidalCategory.whiskerLeft_comp, hbr, Category.assoc]
      have hR : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ sα = g ≫ r := by
        dsimp only [sα]
        rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc, hα_tgt, ← Category.assoc]
        exact congrArg (· ≫ r) hΓ_apex
      rw [hR]
    have h2 : (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G)) =
        curry' (g ≫ r) := by
      refine Eq.trans ?_ h1
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G) =
        (stdSimplex.δ (0 : Fin 2) ≫ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      exact congrArg ((stdSimplex.δ (0 : Fin 2) ≫ G).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    change uncurry' ((SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G))) = _
    rw [h2, uncurry'_curry']
  have hG_src : arrowVertexEquiv P (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G)) =
      CechTruncation.apexEdge (α ≫ arrowEndpoint P 0) := by
    have h1 : (SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
        stdSimplex.δ (1 : Fin 2) ≫ G =
        curry' (CechTruncation.apexEdge (α ≫ arrowEndpoint P 0)) := by
      apply uncurry_injective
      rw [uncurry_natural_left, curry', uncurry_curry]
      dsimp only [G]
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      have hbr : ((Δ[1] : SSet.{u + 2}) ◁
            ((SSet.unitHomEquiv (Δ[0] : SSet.{u + 2})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
              stdSimplex.δ (1 : Fin 2))) ≫
          (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom =
          (ρ_ (Δ[1] : SSet.{u + 2})).hom ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) := by
        ext d s <;> (apply stdSimplex.ext; intro i; rfl)
      rw [← MonoidalCategory.whiskerLeft_comp, hbr, Category.assoc]
      have hL : leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ sα =
          CechTruncation.apexEdge (α ≫ arrowEndpoint P 0) := by
        dsimp only [sα]
        rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc]
        rfl
      rw [hL]
    have h2 : (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G)) =
        curry' (CechTruncation.apexEdge (α ≫ arrowEndpoint P 0)) := by
      refine Eq.trans ?_ h1
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G) =
        (stdSimplex.δ (1 : Fin 2) ≫ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      exact congrArg ((stdSimplex.δ (1 : Fin 2) ≫ G).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    change uncurry' ((SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G))) = _
    rw [h2, uncurry'_curry']
  have hP_fin : AdmitsFiniteColimits P.op :=
    (isInfinityTopos_of_iso_presheaves (C := X) (Iso.refl _)).admitsFiniteColimits_op
  have hFℓ_pb : IsLimitDiagram (arrowCoherentSquare (F ≫ (ihom (Δ[1] : SSet.{u + 2})).map ℓ)) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
      (isCartesianEdge_arrowTarget_postcomp_leftExact hP_fin (isLeftExact_lTopLocalSheafifier hX)
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hF_pb))
  have hGℓ_pb : IsLimitDiagram (arrowCoherentSquare (G ≫ (ihom (Δ[1] : SSet.{u + 2})).map ℓ)) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
      (isCartesianEdge_arrowTarget_postcomp_leftExact hP_fin (isLeftExact_lTopLocalSheafifier hX)
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram G).2 hG_pb))
  have hFG_base : (F ≫ (ihom (Δ[1] : SSet.{u + 2})).map ℓ) ≫
        arrowEndpoint (largeSheaves.{u} X : SSet.{u + 2}) 1 =
      (G ≫ (ihom (Δ[1] : SSet.{u + 2})).map ℓ) ≫
        arrowEndpoint (largeSheaves.{u} X : SSet.{u + 2}) 1 := by
    rw [Category.assoc, Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
      ← Category.assoc, ← Category.assoc, hG_base]
  have hFG_tgt : stdSimplex.δ (0 : Fin 2) ≫ (F ≫ (ihom (Δ[1] : SSet.{u + 2})).map ℓ) =
      stdSimplex.δ (0 : Fin 2) ≫ (G ≫ (ihom (Δ[1] : SSet.{u + 2})).map ℓ) := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    apply (arrowVertexEquiv P).injective
    exact hF_tgt.trans hG_tgt.symm
  have hIff := isEquivalenceEdge_source_iff_of_two_pullbacks hFℓ_pb hGℓ_pb hFG_base hFG_tgt
  have hSrcPost (H : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj P) :
      arrowVertexEquiv (largeSheaves.{u} X : SSet.{u + 2})
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ H ≫ (ihom (Δ[1] : SSet.{u + 2})).map ℓ)) =
        arrowVertexEquiv P (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ H)) ≫ ℓ := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, arrowVertexEquiv_postcomp]
  rw [hSrcPost F, hSrcPost G, hG_src] at hIff
  exact hIff.2 (by
    have hApexEq : CechTruncation.apexEdge (α ≫ arrowEndpoint P 0) ≫ ℓ =
        CechTruncation.apexEdge Ψ := by
      dsimp only [Ψ, CechTruncation.apexEdge]
      simp only [Category.assoc]
    rwa [hApexEq])

/-! ### Section 4: Factorization `λ_X ≃ L ≫ R_X`, colimit preservation, left exactness, and `IsInfinityTopos` -/

/-- **Accessible reflector interface for Unit A (`LTopSheafAccessibleReflector`).**
Packages the essentially `(u + 1)`-small model `C` of `RTop = LTopᵒᵖ`, the generator set `S` in
`lTopPresheaves.{u}`, and the accessible localization reflector
`L : lTopPresheaves.{u} ⟶ lTopSheaves.{u}` obtained via HTT Proposition 5.5.4.15
(`exists_smallSetLocalization`). -/
structure LTopSheafAccessibleReflectorData where
  /-- A `(u + 1)`-small quasicategory `C` modeling `RTop = LTopᵒᵖ`. -/
  smallModel : SSet.{u + 1}
  smallModel_quasicategory : smallModel.Quasicategory
  /-- Categorical equivalence `P_U(C) ≃ Fun(LTop.{u}, spaces.{u + 1})`. -/
  presheafEquiv : PresheafAmbient.presheaves.{u + 1, u + 2} smallModel ⟶ lTopPresheaves.{u}
  presheafEquiv_categoricalEquivalences : SSet.categoricalEquivalences presheafEquiv
  /-- The generator set `S` of colimit-cone comparison arrows in `Fun(LTop.{u}, spaces.{u + 1})`. -/
  generators : Set ((Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u})
  /-- The accessible reflector `L : Fun(LTop.{u}, spaces.{u + 1}) ⟶ Shv̂(LTopᵒᵖ)`. -/
  reflector : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2})
  /-- `L` is left adjoint to the full subcategory inclusion `lTopSheaves.{u}.ι`. -/
  adjunction : IsQuasicategoryLeftAdjoint reflector lTopSheaves.{u}.ι
  /-- Regular cardinal `κ` witnessing accessibility of `lTopSheaves.{u}.ι`. -/
  accessRank : Cardinal.{u + 1}
  accessRank_isRegular : accessRank.IsRegular
  /-- `lTopSheaves.{u}.ι` preserves `(u + 1)`-small `κ`-filtered colimits. -/
  inclusion_preservesKappaFiltered :
    ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K], IsKappaFiltered K accessRank →
      ∀ c : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}),
        IsColimitDiagram c → IsColimitDiagram (c ≫ lTopSheaves.{u}.ι)
  /-- Every `L`-inverted arrow belongs to the `(u + 1)`-strongly saturated closure of `generators`. -/
  inverted_le_stronglySaturated :
    ∀ f : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u},
      IsEquivalenceEdge (f ≫ reflector) →
        f ∈ stronglySaturatedClosure.{u + 2, u + 1} generators

/-- **Strong saturation step:** if `λ_X = lTopLocalComposite hX` inverts every generator in `S`
and every `L`-equivalence lies in `stronglySaturatedClosure S`, then `λ_X` inverts every
`L`-equivalence (`InvertsLocalizationEdges L (lTopLocalComposite hX)`). -/
theorem invertsLocalizationEdges_lTopLocalComposite {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {S : Set ((Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u})}
    (hGen : ∀ f : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u},
      IsEquivalenceEdge (f ≫ L) →
        f ∈ stronglySaturatedClosure.{u + 2, u + 1} S)
    (hS : ∀ g ∈ S, IsEquivalenceEdge (g ≫ lTopLocalComposite.{u} hX)) :
    InvertsLocalizationEdges L (lTopLocalComposite.{u} hX) := by
  have hToposX : IsInfinityTopos.{u + 1, u + 2} (largeSheaves.{u} X : SSet.{u + 2}) :=
    isInfinityTopos_largeSheaves hX
  let EqX : Set ((Δ[1] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})) :=
    {e | IsEquivalenceEdge e}
  have hEqSat : LocalEquivalences.IsStronglySaturated.{u + 2, u + 1} EqX :=
    (LocalEquivalences.isLeast_isStronglySaturated_equivalences
      hToposX.admitsSmallColimits).1
  have hPreSat : LocalEquivalences.IsStronglySaturated.{u + 2, u + 1}
      ((· ≫ lTopLocalComposite.{u} hX) ⁻¹' EqX) :=
    LocalEquivalences.IsStronglySaturated.preimage (lTopLocalComposite.{u} hX)
      admitsSmallColimits_lTopPresheaves.{u} hToposX.admitsSmallColimits
      (preservesSmallColimits_lTopLocalComposite hX) hEqSat
  intro x y e he
  let f : (Δ[1] : SSet.{u + 2}) ⟶ lTopPresheaves.{u} := SSet.yonedaEquiv.symm e.edge
  have hfL : IsEquivalenceEdge (f ≫ L) := by
    have hmap : (SSet.Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge = (e.map L).edge := by
      rw [SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    exact isIso_homMk_of_edge_eq (e.map L) _ hmap.symm he
  have hMem : f ∈ stronglySaturatedClosure.{u + 2, u + 1} S := hGen f hfL
  have hfLam : IsEquivalenceEdge (f ≫ lTopLocalComposite.{u} hX) :=
    mem_stronglySaturatedClosure_iff.1 hMem _ hPreSat hS
  have hmapLam : (SSet.Edge.mk' (SSet.yonedaEquiv (f ≫ lTopLocalComposite.{u} hX))).edge =
      (e.map (lTopLocalComposite.{u} hX)).edge := by
    rw [SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  exact isIso_homMk_of_edge_eq _ (e.map (lTopLocalComposite.{u} hX)) hmapLam hfLam

/-- **Factorization `λ_X ≃ L ≫ R_X` (conditional on localization-edge inversion `hInv`):**
if `L ⊣ lTopSheaves.ι` is a localization whose inverted arrows are inverted by `λ_X`, then
`L ≫ lTopSheafRestriction hX` is homotopic to `lTopLocalComposite hX`. -/
theorem areHomotopic_reflector_comp_lTopSheafRestriction {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L lTopSheaves.{u}.ι)
    (hInv : InvertsLocalizationEdges L (lTopLocalComposite.{u} hX)) :
    AreHomotopic (L ≫ lTopSheafRestriction.{u} hX) (lTopLocalComposite.{u} hX) := by
  have hLoc : IsLocalizationFunctor L := ⟨lTopSheaves.{u}.ι, hL, isFullyFaithful_lTopSheaves_ι⟩
  obtain ⟨R₀, ⟨eR₀⟩⟩ := (hLoc.mem_essImage_precomposition_iff (lTopLocalComposite.{u} hX)).2 hInv
  let R : (lTopSheaves.{u} : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2}) :=
    (functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv R₀)
  have hLR : AreHomotopic (L ≫ R) (lTopLocalComposite.{u} hX) := by
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    apply Quotient.sound
    have hEq : (SSet.mapHomotopyCategory ((pre L).app (largeSheaves.{u} X : SSet.{u + 2}))).obj R₀ =
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (L ≫ R)) := by
      have hR0 : functionSpaceVertexEquiv _ _ R = SSet.HomotopyCategory.objEquiv R₀ :=
        Equiv.apply_symm_apply _ _
      rw [← functionSpaceVertexEquiv_pre, hR0]
      rfl
    exact ⟨eqToIso hEq.symm ≪≫ eR₀⟩
  have hιL : AreHomotopic (lTopSheaves.{u}.ι ≫ L) (𝟙 (lTopSheaves.{u} : SSet.{u + 2})) := by
    unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop at L hL ⊢
    exact areHomotopic_ι_comp_reflector hL
  have hR_eq : AreHomotopic R (lTopSheafRestriction.{u} hX) := by
    have h1 : AreHomotopic R ((lTopSheaves.{u}.ι ≫ L) ≫ R) := by
      have hRefl := hιL.symm.comp_right R
      rwa [Category.id_comp] at hRefl
    have h2 : AreHomotopic (lTopSheaves.{u}.ι ≫ (L ≫ R))
        (lTopSheaves.{u}.ι ≫ lTopLocalComposite.{u} hX) :=
      hLR.comp_left lTopSheaves.{u}.ι
    have h3 : AreHomotopic (lTopSheaves.{u}.ι ≫ lTopLocalComposite.{u} hX)
        (lTopSheafRestriction.{u} hX) :=
      areHomotopic_lTopSheaves_ι_comp_localComposite hX
    exact (h1.trans (by rwa [← Category.assoc] at h2)).trans h3
  exact (hR_eq.symm.comp_left L).trans hLR

/-- **Colimit preservation of `lTopSheafRestriction hX` from `L ≫ R_X ≃ λ_X`.**
Because `λ_X` preserves `(u + 1)`-small colimits and colimits in the reflective subcategory
`lTopSheaves.{u}` are reflected from `lTopPresheaves.{u}` by `L`, `lTopSheafRestriction hX`
preserves all `(u + 1)`-small colimits. -/
theorem preservesSmallColimits_lTopSheafRestriction_of_factorization {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L lTopSheaves.{u}.ι)
    (hFac : AreHomotopic (L ≫ lTopSheafRestriction.{u} hX) (lTopLocalComposite.{u} hX)) :
    PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopSheafRestriction.{u} hX) := by
  intro K hK q hq
  let : FunctorToTypes.Small.{u + 1} K := hK
  obtain ⟨t, ht, htc⟩ := @admitsSmallColimits_lTopPresheaves.{u} K hK
    (simplicialRightConeDiagram.app K ≫ q ≫ lTopSheaves.{u}.ι)
  obtain ⟨f, hf⟩ := htc.exists_isConeMorphism ht
  have hιL : AreHomotopic (lTopSheaves.{u}.ι ≫ L) (𝟙 (lTopSheaves.{u} : SSet.{u + 2})) := by
    unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop at L hL ⊢
    exact areHomotopic_ι_comp_reflector hL
  have hLf : IsEquivalenceEdge (f ≫ L) := by
    refine ((hf.comp L).isColimitDiagram_iff (hL.isColimitDiagram_comp t htc)).1 ?_
    rw [Category.assoc]
    exact (isColimitDiagram_comp_iff_of_areHomotopic hιL q).2 (by rwa [Category.comp_id])
  have hfLam : IsEquivalenceEdge (f ≫ lTopLocalComposite.{u} hX) := by
    have hfLR : IsEquivalenceEdge ((f ≫ L) ≫ lTopSheafRestriction.{u} hX) :=
      isEquivalenceEdge_of_comp_functor hLf (lTopSheafRestriction.{u} hX)
    rw [Category.assoc] at hfLR
    exact (isEquivalenceEdge_iff_of_areHomotopic (hFac.comp_left f)).1 hfLR
  have hColimLam : IsColimitDiagram ((q ≫ lTopSheaves.{u}.ι) ≫ lTopLocalComposite.{u} hX) :=
    ((hf.comp (lTopLocalComposite.{u} hX)).isColimitDiagram_iff
      (preservesSmallColimits_lTopLocalComposite hX t htc)).2 hfLam
  rw [Category.assoc] at hColimLam
  exact (isColimitDiagram_comp_iff_of_areHomotopic
    (areHomotopic_lTopSheaves_ι_comp_localComposite hX) q).1 hColimLam

private theorem mem_invertedArrows_iff_isEquivalenceEdge_local {A B : SSet.{u + 2}} [B.Quasicategory]
    (F : A ⟶ B) (h : (Δ[1] : SSet.{u + 2}) ⟶ A) :
    h ∈ invertedArrows F ↔ IsEquivalenceEdge (h ≫ F) :=
  (isIso_homMk_iff_nonempty_invStruct _).symm

/-- **Exact intersection formula `{h | L h equiv} = ⋂_X {h | λ_X h equiv}` (conditional on the
local factorizations `hFac`).** -/
theorem invertedArrows_reflector_eq_iInter_localComposites
    {L : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hFac : ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
      AreHomotopic (L ≫ lTopSheafRestriction.{u} hX) (lTopLocalComposite.{u} hX)) :
    invertedArrows L =
      ⋂ i : ToposObj.{u}, invertedArrows (lTopLocalComposite.{u} i.isTopos) := by
  ext h
  simp only [Set.mem_iInter, mem_invertedArrows_iff_isEquivalenceEdge_local]
  rw [isEquivalenceEdge_lTopSheaves_iff_restrictions (h ≫ L)]
  constructor
  · intro hAll i
    have h1 := hAll i.space i.isTopos
    rw [Category.assoc] at h1
    exact (isEquivalenceEdge_iff_of_areHomotopic ((hFac i.space i.isTopos).comp_left h)).1 h1
  · intro hAll X hX
    have h1 := hAll ⟨X, hX⟩
    rw [Category.assoc]
    exact (isEquivalenceEdge_iff_of_areHomotopic ((hFac X hX).comp_left h)).2 h1

/-- **Pullback stability of `invertedArrows L` (conditional on the local factorizations `hFac`).**
Given factorizations `L ≫ lTopSheafRestriction hX ≃ λ_X` for all ∞-topoi `X`, because each `λ_X`
is left exact, each `invertedArrows λ_X` is pullback-stable, and hence so is their intersection
`invertedArrows L`. -/
theorem isPullbackStableArrowClass_invertedArrows_reflector
    {L : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hFac : ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
      AreHomotopic (L ≫ lTopSheafRestriction.{u} hX) (lTopLocalComposite.{u} hX)) :
    IsPullbackStableArrowClass (invertedArrows L) := by
  rw [invertedArrows_reflector_eq_iInter_localComposites hFac]
  intro F hPb hTgt
  simp only [Set.mem_iInter] at hTgt ⊢
  intro i
  have hPb_i : IsPullbackStableArrowClass (invertedArrows (lTopLocalComposite.{u} i.isTopos)) :=
    (isLeftExact_lTopLocalComposite i.isTopos).isPullbackStable_invertedArrows
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        admitsFiniteColimits_op_lTopPresheaves.{u})
  exact hPb_i F hPb (hTgt i)

/-- **Left exactness of `L` (HTT Proposition 6.2.1.1).** Any localization reflector
`L : lTopPresheaves.{u} ⟶ lTopSheaves.{u}` factoring every `λ_X` through `lTopSheafRestriction hX`
is left exact. -/
theorem isLeftExact_reflector_of_localFactorizations
    {L : lTopPresheaves.{u} ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L lTopSheaves.{u}.ι)
    (hFac : ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
      AreHomotopic (L ≫ lTopSheafRestriction.{u} hX) (lTopLocalComposite.{u} hX)) :
    IsLeftExact L := by
  have hLoc : IsLocalizationFunctor L := ⟨lTopSheaves.{u}.ι, hL, isFullyFaithful_lTopSheaves_ι⟩
  exact (isLeftExact_iff_isPullbackStable_invertedArrows L
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      admitsFiniteColimits_op_lTopPresheaves.{u}) hLoc).2
    (isPullbackStableArrowClass_invertedArrows_reflector hFac)

/-- Every `λ_X` factors through `D.reflector` via `lTopSheafRestriction hX` (conditional on
`HasSlicePullbackColimitCharts` on `D.generators`). -/
theorem LTopSheafAccessibleReflectorData.areHomotopic_reflector_comp_lTopSheafRestriction
    (D : LTopSheafAccessibleReflectorData.{u})
    (hCharts : ∀ g ∈ D.generators, HasSlicePullbackColimitCharts.{u} g)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    AreHomotopic (D.reflector ≫ lTopSheafRestriction.{u} hX) (lTopLocalComposite.{u} hX) :=
  LTopSheafLeftExactness.areHomotopic_reflector_comp_lTopSheafRestriction hX D.adjunction
    (invertsLocalizationEdges_lTopLocalComposite hX D.inverted_le_stronglySaturated fun g hg ↦
      isEquivalenceEdge_lTopLocalComposite_of_slicePullbackColimitCharts hX (hCharts g hg))

/-- **HTT Lemma 6.3.5.21 (colimit preservation of restrictions, conditional on `D` and
`HasSlicePullbackColimitCharts`).**
For every ∞-topos `X` in universe `u`, `lTopSheafRestriction hX` preserves all `(u + 1)`-small
colimits. -/
theorem LTopSheafAccessibleReflectorData.preservesSmallColimits_lTopSheafRestriction
    (D : LTopSheafAccessibleReflectorData.{u})
    (hCharts : ∀ g ∈ D.generators, HasSlicePullbackColimitCharts.{u} g)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopSheafRestriction.{u} hX) :=
  preservesSmallColimits_lTopSheafRestriction_of_factorization hX D.adjunction
    (D.areHomotopic_reflector_comp_lTopSheafRestriction hCharts hX)

/-- **HTT Lemma 6.3.5.21 (left exactness of the reflector, conditional on `D` and
`HasSlicePullbackColimitCharts`).** -/
theorem LTopSheafAccessibleReflectorData.isLeftExact_reflector
    (D : LTopSheafAccessibleReflectorData.{u})
    (hCharts : ∀ g ∈ D.generators, HasSlicePullbackColimitCharts.{u} g) :
    IsLeftExact D.reflector :=
  isLeftExact_reflector_of_localFactorizations D.adjunction fun _ hX ↦
    D.areHomotopic_reflector_comp_lTopSheafRestriction hCharts hX

/-- **HTT Lemma 6.3.5.21 (`Shv̂(LTopᵒᵖ)` is a large ∞-topos, conditional on `D` and
`HasSlicePullbackColimitCharts`).** -/
theorem LTopSheafAccessibleReflectorData.isInfinityTopos_lTopSheaves
    (D : LTopSheafAccessibleReflectorData.{u})
    (hCharts : ∀ g ∈ D.generators, HasSlicePullbackColimitCharts.{u} g) :
    IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) := by
  let : D.smallModel.Quasicategory := D.smallModel_quasicategory
  exact isInfinityTopos_of_presheafEquivalence D.presheafEquiv_categoricalEquivalences
    D.adjunction isFullyFaithful_lTopSheaves_ι (D.isLeftExact_reflector hCharts)
    D.accessRank_isRegular D.inclusion_preservesKappaFiltered

/-- **HTT Lemma 6.3.5.21 (assembled conclusions, modulo accessible reflector and slice-pullback
charts).** Given an accessible reflector `D : LTopSheafAccessibleReflectorData.{u}` whose
generators satisfy `HasSlicePullbackColimitCharts`, `lTopSheaves.{u}` is an ∞-topos in universe
`u + 1`, `D.reflector` is left exact, and every restriction functor
`lTopSheafRestriction hX : lTopSheaves.{u} ⟶ largeSheaves.{u} X` preserves all `(u + 1)`-small
colimits and is left exact. -/
theorem LTopSheafAccessibleReflectorData.lemma_6_3_5_21
    (D : LTopSheafAccessibleReflectorData.{u})
    (hCharts : ∀ g ∈ D.generators, HasSlicePullbackColimitCharts.{u} g) :
    IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) ∧
      IsLeftExact D.reflector ∧
      ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
        PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopSheafRestriction.{u} hX) ∧
          IsLeftExact (lTopSheafRestriction.{u} hX) :=
  ⟨D.isInfinityTopos_lTopSheaves hCharts, D.isLeftExact_reflector hCharts,
    fun _ hX ↦ ⟨D.preservesSmallColimits_lTopSheafRestriction hCharts hX,
      isLeftExact_lTopSheafRestriction hX⟩⟩

/-! ### Section 5: Direct instantiation with Unit A's `LTopSheafAccessibleReflector` -/

/-- Canonical `LTopSheafAccessibleReflectorData.{u}` instantiated directly from Unit A
(`HigherToposTheory.Chapter6.LTopSheafAccessibleReflector`): small model `rTopSmallModel.{u}`,
generator set `lTopSheafGenerators.{u}`, and accessible reflector `lTopSheafReflector.{u}`. -/
@[expose] def lTopSheafAccessibleReflectorData : LTopSheafAccessibleReflectorData.{u} where
  smallModel := rTopSmallModel.{u}
  smallModel_quasicategory := quasicategory_rTopSmallModel.{u}
  presheafEquiv :=
    (uliftFunctorSelfIso.{u + 2} (printedPresheaves rTopSmallModel.{u})).hom ≫
      lTopPresheavesFromModel.{u}
  presheafEquiv_categoricalEquivalences :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      categoricalEquivalences_lTopPresheavesFromModel.{u}
  generators := lTopSheafGenerators.{u}
  reflector := lTopSheafReflector.{u}
  adjunction := isQuasicategoryLeftAdjoint_lTopSheafReflector.{u}
  accessRank := exists_kappaContinuous_lTopSheaves_ι.{u}.choose
  accessRank_isRegular := exists_kappaContinuous_lTopSheaves_ι.{u}.choose_spec.domain.isRegular
  inclusion_preservesKappaFiltered := fun hK c hc ↦
    exists_kappaContinuous_lTopSheaves_ι.{u}.choose_spec.preserves_colimit hK c hc
  inverted_le_stronglySaturated := fun f hf ↦
    (isEquivalenceEdge_comp_lTopSheafReflector_iff.{u} f).1 hf

@[simp]
theorem lTopSheafAccessibleReflectorData_generators :
    lTopSheafAccessibleReflectorData.{u}.generators = lTopSheafGenerators.{u} :=
  rfl

@[simp]
theorem lTopSheafAccessibleReflectorData_reflector :
    lTopSheafAccessibleReflectorData.{u}.reflector = lTopSheafReflector.{u} :=
  rfl

/-- **Factorization of `λ_X` through `lTopSheafReflector` (conditional on
`HasSlicePullbackColimitCharts` on `lTopSheafGenerators.{u}`).** -/
theorem areHomotopic_lTopSheafReflector_comp_lTopSheafRestriction
    (hCharts : ∀ g ∈ lTopSheafGenerators.{u}, HasSlicePullbackColimitCharts.{u} g)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    AreHomotopic (lTopSheafReflector.{u} ≫ lTopSheafRestriction.{u} hX)
      (lTopLocalComposite.{u} hX) :=
  lTopSheafAccessibleReflectorData.{u}.areHomotopic_reflector_comp_lTopSheafRestriction hCharts hX

/-- **HTT Lemma 6.3.5.21 (colimit preservation of restrictions, conditional on
`HasSlicePullbackColimitCharts`).** For every ∞-topos `X` in universe `u`,
`lTopSheafRestriction hX` preserves all `(u + 1)`-small colimits. -/
theorem preservesSmallColimits_lTopSheafRestriction_of_slicePullbackCharts
    (hCharts : ∀ g ∈ lTopSheafGenerators.{u}, HasSlicePullbackColimitCharts.{u} g)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopSheafRestriction.{u} hX) :=
  lTopSheafAccessibleReflectorData.{u}.preservesSmallColimits_lTopSheafRestriction hCharts hX

/-- **HTT Lemma 6.3.5.21 (left exactness of `lTopSheafReflector`, conditional on
`HasSlicePullbackColimitCharts`).** -/
theorem isLeftExact_lTopSheafReflector_of_slicePullbackCharts
    (hCharts : ∀ g ∈ lTopSheafGenerators.{u}, HasSlicePullbackColimitCharts.{u} g) :
    IsLeftExact lTopSheafReflector.{u} :=
  lTopSheafAccessibleReflectorData.{u}.isLeftExact_reflector hCharts

/-- **HTT Lemma 6.3.5.21 (`lTopSheaves` is a large ∞-topos, conditional on
`HasSlicePullbackColimitCharts`).** -/
theorem isInfinityTopos_lTopSheaves_of_slicePullbackCharts
    (hCharts : ∀ g ∈ lTopSheafGenerators.{u}, HasSlicePullbackColimitCharts.{u} g) :
    IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) :=
  lTopSheafAccessibleReflectorData.{u}.isInfinityTopos_lTopSheaves hCharts

/-- **HTT Lemma 6.3.5.21 (conditional A+B assembly under `HasSlicePullbackColimitCharts`).**
Given the coherent slice-pullback colimit-chart condition `HasSlicePullbackColimitCharts` for
every generator in `lTopSheafGenerators.{u}`, `lTopSheaves.{u}` is an ∞-topos in universe `u + 1`,
`lTopSheafReflector.{u}` is left exact, and every restriction
`lTopSheafRestriction hX : lTopSheaves.{u} ⟶ largeSheaves.{u} X` preserves all `(u + 1)`-small
colimits and is left exact. -/
theorem lemma_6_3_5_21_of_slicePullbackCharts
    (hCharts : ∀ g ∈ lTopSheafGenerators.{u}, HasSlicePullbackColimitCharts.{u} g) :
    IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) ∧
      IsLeftExact lTopSheafReflector.{u} ∧
      ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
        PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopSheafRestriction.{u} hX) ∧
          IsLeftExact (lTopSheafRestriction.{u} hX) :=
  lTopSheafAccessibleReflectorData.{u}.lemma_6_3_5_21 hCharts

end

end HigherToposTheory.LTopSheafLeftExactness
