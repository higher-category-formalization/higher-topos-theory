module

public import HigherToposTheory.Chapter5.FactorizationLocalization
public import HigherToposTheory.Chapter5.LiteralPresentableSections
public import HigherToposTheory.Chapter5.PresentableSmallLimits
public import HigherToposTheory.Chapter5.TruncationReflection
public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
public import HigherToposTheory.Chapter6.PresentableArrowPullbacks
public import HigherToposTheory.Chapter6.TruncatedMorphismReflection
public import HigherToposTheory.Chapter6.TruncatedTransformationAccessibility

import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.TruncationConnectivityDescent

/-!
# Truncated morphisms form a strongly reflective subcategory of `Fun(Δ¹, X)` (HTT Lemma 6.5.2.6)

Complete formalization of
[HTT Lemma 6.5.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=685)
(April 9, 2017, printed p. 667):

> Let `𝒳` be a presentable ∞-category and let `−2 ≤ n < ∞`. Let `𝒞` be the full subcategory of
> `Fun(Δ¹, 𝒳)` spanned by the `n`-truncated morphisms. Then `𝒞` is a strongly reflective
> subcategory of `Fun(Δ¹, 𝒳)`.

## Proof outline

The proof follows the printed argument verbatim:

1. **Pullbacks and fiberwise truncation reflection**:
   - Every presentable ∞-category `X` admits small limits (HTT Corollary 5.5.2.4,
     `IsPresentableQuasicategory.exists_limitDiagram`), in particular pullbacks, so target
     evaluation `Fun(Δ¹, X) ⟶ X` is a Cartesian fibration (`presentableHasPullbacks`).
   - Every presentable ∞-category admits `k`-truncation reflectors for `k ≥ -2`
     (HTT Proposition 5.5.6.18, `TruncationReflection.exists_accessibleTruncationReflection`),
     discharging `presentableTruncationReflective`.
   - Applying `isReflectiveSubcategory_truncatedMorphismProperty_of_isPresentable` (which
     implements HTT Lemma 6.5.2.4 on target evaluation `Fun(Δ¹, X) ⟶ Fun({1}, X)`) yields
     reflectivity of `truncatedMorphismProperty n X` for all `n : ℤ`
     (`IsPresentableQuasicategory.isReflectiveSubcategory_truncatedMorphismProperty`).
2. **Repleteness and accessibility**:
   - `truncatedMorphismProperty n X` is closed under isomorphisms in `Fun(Δ¹, X).HomotopyCategory`
     (`isClosedUnderIsomorphisms_truncatedMorphismProperty`).
   - By HTT Lemma 6.5.2.5 (`IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedMorphismProperty`),
     `truncatedMorphismProperty n X` is an accessible subcategory of `Fun(Δ¹, X)`.
3. **Strong reflectivity and accessible localization**:
   - Since `Fun(Δ¹, X)` is presentable, reflectivity + repleteness + `Ind_κ`-accessibility
     yields an accessible localization `IsAccessibleLocalization.{u} (truncatedMorphismProperty n X)`
     (via `isIndAccessible_essentialImageSubcategory_tfae`), and hence by the 4-way equivalence
     `LiteralPresentableSections.isAccessibleLocalization_tfae_of_presentable`:
     - strong reflectivity (`PresentableSectionLocalization.IsStronglyReflectiveSubcategory`),
     - an accessible localization endofunctor `L ≫ ι` commuting with small `κ`-filtered colimits,
     - characterization as `S`-local objects for a small set `S` of arrows in `Fun(Δ¹, X)`.

## Main results

* `PresentableTruncatedMorphisms.presentableHasPullbacks` and `presentableTruncationReflective`:
  discharge the two named inputs of `Chapter6/TruncatedMorphismReflection`.
* `IsPresentableQuasicategory.isReflectiveSubcategory_truncatedMorphismProperty`: reflectivity of
  `truncatedMorphismProperty n X` in `Fun(Δ¹, X)` at any ambient universe `max (u + 1) w` and any
  `n : ℤ`.
* `isClosedUnderIsomorphisms_truncatedMorphismProperty`: repleteness of `truncatedMorphismProperty`.
* `rightClassArrowObjects_truncatedEdges_eq_truncatedMorphismProperty`: identification of
  `rightClassArrowObjects (truncatedEdges X n)` with `truncatedMorphismProperty n X`.
* `IsPresentableQuasicategory.isStronglyReflectiveSubcategory_truncatedMorphismProperty`:
  **HTT Lemma 6.5.2.6**, strong reflectivity of `truncatedMorphismProperty n X` in `Fun(Δ¹, X)`.
* `isStronglyReflectiveSubcategory_truncatedMorphismProperty`: literal-presentability variant
  (`IsIndAccessible X ∧ AdmitsSmallColimits X`).
* `IsPresentableQuasicategory.isAccessibleLocalization_truncatedMorphismProperty`,
  `IsPresentableQuasicategory.exists_accessibleTruncatedArrowReflector`, and
  `IsPresentableQuasicategory.exists_small_isLocal_truncatedMorphismProperty`: accessible
  localization, accessible reflector endofunctor, and small-set locality forms of Lemma 6.5.2.6.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LiteralPresentableSections
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Discharging the reflectivity inputs of `TruncatedMorphismReflection` -/

/-- Discharges `PresentableHasPullbacks` from HTT Corollary 5.5.2.4. -/
theorem PresentableTruncatedMorphisms.presentableHasPullbacks :
    PresentableHasPullbacks.{u, max (u + 1) w} :=
  fun _ _ hX ↦ hX.isCartesianFibration_arrowTarget

/-- Discharges `PresentableTruncationReflective` from HTT Proposition 5.5.6.18. -/
theorem presentableTruncationReflective : PresentableTruncationReflective.{u, max (u + 1) w} := by
  intro C _ hC k hk
  have hInd : IsIndPresentableQuasicategory.{u, w} C :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC
  obtain ⟨_, L, hL, _⟩ := TruncationReflection.exists_accessibleTruncationReflection hk hInd
  exact ⟨L, hL⟩

/-- **HTT Lemma 6.5.2.6, unconditional reflectivity.** For every presentable ∞-category `X`
(in any ambient universe `max (u + 1) w`) and every integer `n : ℤ`, the full subcategory of
`Fun(Δ¹, X)` spanned by the `n`-truncated morphisms is reflective. -/
theorem IsPresentableQuasicategory.isReflectiveSubcategory_truncatedMorphismProperty
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X) (n : ℤ) :
    IsReflectiveSubcategory (truncatedMorphismProperty n X) := by
  by_cases hn : -2 ≤ n
  · exact isReflectiveSubcategory_truncatedMorphismProperty_of_isPresentable
      PresentableTruncatedMorphisms.presentableHasPullbacks.{u, w}
      presentableTruncationReflective.{u, w} hX hn
  · have hle : n ≤ -2 := by omega
    have hEq : truncatedMorphismProperty n X = truncatedMorphismProperty (-2) X := by
      funext v
      exact propext (isTruncatedMorphism_iff_neg_two_of_le hle _)
    rw [hEq]
    exact isReflectiveSubcategory_truncatedMorphismProperty_neg_two hX.isCartesianFibration_arrowTarget

/-! ### Section 2: Repleteness and comparison with `rightClassArrowObjects` -/

/-- `n`-truncated morphisms are closed under isomorphisms in `Fun(Δ¹, X).HomotopyCategory`. -/
theorem isClosedUnderIsomorphisms_truncatedMorphismProperty {X : SSet.{u}} [X.Quasicategory]
    (n : ℤ) : (truncatedMorphismProperty n X).IsClosedUnderIsomorphisms where
  of_iso {a b} i ha := by
    induction a using SSet.HomotopyCategory.rec with | mk v =>
    induction b using SSet.HomotopyCategory.rec with | mk w =>
    let i₀ := (mapHomotopyCategory (arrowEndpoint X 0)).mapIso i
    let i₁ := (mapHomotopyCategory (arrowEndpoint X 1)).mapIso i
    have hv : IsTruncatedMorphism n (ArrowHomotopyComparison.evaluatedEdge v) :=
      (isTruncatedMorphism_iff_of_edge_eq
        ((ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v).trans
          (arrowVertexEdge_edge_eq v).symm)).2 ha
    have hw : IsTruncatedMorphism n (ArrowHomotopyComparison.evaluatedEdge w) :=
      (isTruncatedMorphism_iff_of_commSq i₀ i₁
        (ArrowHomotopyComparison.evaluatedEdge_naturality i.hom).symm n).1 hv
    exact (isTruncatedMorphism_iff_of_edge_eq
      ((ArrowHomotopyComparison.evaluatedEdge_edge_uncurry w).trans
        (arrowVertexEdge_edge_eq w).symm)).1 hw

/-- The `rightClassArrowObjects (truncatedEdges X n)` predicate used by factorization-system
localizations coincides with `truncatedMorphismProperty n X`. -/
theorem rightClassArrowObjects_truncatedEdges_eq_truncatedMorphismProperty
    {X : SSet.{u}} [X.Quasicategory] (n : ℤ) :
    rightClassArrowObjects (truncatedEdges X n) = truncatedMorphismProperty n X := by
  funext a
  induction a using SSet.HomotopyCategory.rec with | mk v =>
  exact propext (isTruncatedMorphism_iff_of_edge_eq (arrowVertexEdge_edge_eq v).symm)

/-! ### Section 3: HTT Lemma 6.5.2.6 (strong reflectivity and accessible localization) -/

/-- **HTT Lemma 6.5.2.6, accessible localization form.** For every presentable ∞-category
`X : SSet.{u + 1}` and every integer `n : ℤ`, `truncatedMorphismProperty n X` is an accessible
localization of `Fun(Δ¹, X)`: it is replete and admits a left adjoint `L` whose localization
endofunctor `L ≫ ι` preserves `u`-small `κ`-filtered colimits for some `u`-small regular cardinal
`κ`. -/
theorem IsPresentableQuasicategory.isAccessibleLocalization_truncatedMorphismProperty
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (n : ℤ) :
    IsAccessibleLocalization.{u} (truncatedMorphismProperty n X) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let P := truncatedMorphismProperty n X
  let : (fullSubcategory Arr P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  have hArrPres : IsPresentableQuasicategory.{u, u + 1} Arr :=
    hX.finitePosetDiagrams (ULift.{u} (Fin 2)) (stdSimplexIsoULiftNerve 1)
  have hArrInd : IsIndAccessible.{u} Arr :=
    (isPresentableQuasicategory_iff_isIndAccessible.1 hArrPres).1
  have hRep : P.IsClosedUnderIsomorphisms :=
    isClosedUnderIsomorphisms_truncatedMorphismProperty n
  obtain ⟨L, hAdj⟩ :=
    IsPresentableQuasicategory.isReflectiveSubcategory_truncatedMorphismProperty.{u, u} hX n
  have hInd : IsIndAccessible.{u} (fullSubcategory Arr P : SSet.{u + 1}) :=
    (hX.isIndAccessibleSubcategory_truncatedMorphismProperty n).1
  have hLocEnd : IsLocalizationEndofunctor (L ≫ (fullSubcategory Arr P).ι) :=
    ⟨(fullSubcategory Arr P : SSet.{u + 1}), inferInstance, L, (fullSubcategory Arr P).ι,
      hAdj, isFullyFaithful_fullSubcategory_ι P, NaturallyEquivalent.refl _⟩
  have hTFAE := isIndAccessible_essentialImageSubcategory_tfae hArrInd
    (L ≫ (fullSubcategory Arr P).ι) hLocEnd
  have h2 : ∃ (D : SSet.{u + 1}) (_ : D.Quasicategory) (f : Arr ⟶ D) (g : D ⟶ Arr),
      IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g ∧
        IsIndAccessible.{u} D ∧ NaturallyEquivalent (f ≫ g) (L ≫ (fullSubcategory Arr P).ι) :=
    ⟨(fullSubcategory Arr P : SSet.{u + 1}), inferInstance, L, (fullSubcategory Arr P).ι,
      hAdj, isFullyFaithful_fullSubcategory_ι P, hInd, NaturallyEquivalent.refl _⟩
  exact ⟨hRep, L, hAdj, (hTFAE.out 2 3).1 h2⟩

/-- **HTT Lemma 6.5.2.6.** Let `X` be a presentable ∞-category and let `n : ℤ` (in particular
`-2 ≤ n < ∞`). Then the full subcategory `truncatedMorphismProperty n X` of `Fun(Δ¹, X)` spanned
by the `n`-truncated morphisms is a strongly reflective subcategory of `Fun(Δ¹, X)`. -/
theorem IsPresentableQuasicategory.isStronglyReflectiveSubcategory_truncatedMorphismProperty
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (n : ℤ) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (truncatedMorphismProperty n X) := by
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hArrPres : IsPresentableQuasicategory.{u, u + 1} ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    hX.finitePosetDiagrams (ULift.{u} (Fin 2)) (stdSimplexIsoULiftNerve 1)
  exact (isAccessibleLocalization_iff_isStronglyReflectiveSubcategory hArrPres
    (truncatedMorphismProperty n X)).1 (hX.isAccessibleLocalization_truncatedMorphismProperty n)

/-- **HTT Lemma 6.5.2.6** under the literal `Ind_κ` presentability convention
(`IsIndAccessible X ∧ AdmitsSmallColimits X`). -/
theorem isStronglyReflectiveSubcategory_truncatedMorphismProperty
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsIndAccessible.{u} X ∧ AdmitsSmallColimits.{u, u + 1} X) (n : ℤ) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (truncatedMorphismProperty n X) :=
  (isPresentableQuasicategory_iff_isIndAccessible.2 hX).isStronglyReflectiveSubcategory_truncatedMorphismProperty n

/-- **HTT Lemma 6.5.2.6, accessible reflector endofunctor form.** For every presentable
∞-category `X` and every `n : ℤ`, the inclusion of the `n`-truncated morphisms into `Fun(Δ¹, X)`
admits a left adjoint `L` such that the localization endofunctor `L ≫ ι` is `κ`-continuous for
some `u`-small regular cardinal `κ` (and hence an accessible endofunctor of `Fun(Δ¹, X)`). -/
theorem IsPresentableQuasicategory.exists_accessibleTruncatedArrowReflector
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (n : ℤ) :
    ∃ L : (ihom (Δ[1] : SSet.{u + 1})).obj X ⟶
        (fullSubcategory _ (truncatedMorphismProperty n X) : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory _ _).ι ∧
        ∃ κ : Cardinal.{u},
          IsSmallKappaContinuous.{u + 1, u, u} (L ≫ (fullSubcategory _ _).ι) κ ∧
          IsKappaContinuousOfSize (L ≫ (fullSubcategory _ _).ι) κ ∧
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (L ≫ (fullSubcategory _ _).ι) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hArrPres : IsPresentableQuasicategory.{u, u + 1} Arr :=
    hX.finitePosetDiagrams (ULift.{u} (Fin 2)) (stdSimplexIsoULiftNerve 1)
  have hArrAcc : AccessibleFunctorsDefinition.IsAccessible.{u} Arr :=
    AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2
      (isPresentableQuasicategory_iff_isIndAccessible.1 hArrPres).1
  obtain ⟨-, L, hAdj, κ, hCont⟩ := hX.isAccessibleLocalization_truncatedMorphismProperty n
  exact ⟨L, hAdj, κ, hCont,
    ⟨hCont.domain.quasicategory, hCont.codomain, hCont.domain.isRegular,
      hCont.domain.exists_colimit, hCont.preserves_colimit⟩,
    ⟨hArrAcc, κ, hCont⟩⟩

/-- **HTT Lemma 6.5.2.6, small-set locality form.** For every presentable ∞-category `X` and
every `n : ℤ`, there exists a `u`-small set `S` of morphisms in `Fun(Δ¹, X)` whose `S`-local
objects are precisely the `n`-truncated morphisms of `X`. -/
theorem IsPresentableQuasicategory.exists_small_isLocal_truncatedMorphismProperty
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (n : ℤ) :
    ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X), Small.{u} S ∧
      ∀ v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
        truncatedMorphismProperty n X (SSet.HomotopyCategory.mk v) ↔
          LocalEquivalences.IsLocal S v := by
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hArrPres : IsPresentableQuasicategory.{u, u + 1} ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    hX.finitePosetDiagrams (ULift.{u} (Fin 2)) (stdSimplexIsoULiftNerve 1)
  exact (isAccessibleLocalization_iff_exists_small_isLocal hArrPres
    (truncatedMorphismProperty n X)).1 (hX.isAccessibleLocalization_truncatedMorphismProperty n)

/-- **HTT Lemma 6.5.2.6**, stated with `rightClassArrowObjects (truncatedEdges X n)` for direct
compatibility with `InfinityToposArrowTruncation` and `ConnectiveTruncatedFactorizationSystem`. -/
theorem IsPresentableQuasicategory.isStronglyReflectiveSubcategory_rightClassArrowObjects_truncatedEdges
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (n : ℤ) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (rightClassArrowObjects (truncatedEdges X n)) := by
  rw [rightClassArrowObjects_truncatedEdges_eq_truncatedMorphismProperty]
  exact hX.isStronglyReflectiveSubcategory_truncatedMorphismProperty n

end

end HigherToposTheory
