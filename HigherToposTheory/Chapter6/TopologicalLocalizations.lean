module

public import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
public import HigherToposTheory.Chapter6.LeftExactLocalizations
public import HigherToposTheory.Chapter6.TopologicalStronglySaturated

/-!
# Topological localizations are accessible and left exact

This module formalizes
[HTT Corollary 6.2.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=595)
(April 9, 2017, printed p. 577): every topological localization `L : X ⟶ Y` of a presentable
quasicategory is accessible and left exact.

Topological strongly saturated classes and topological localizations (HTT Definition 6.2.1.4,
`IsTopologicalStronglySaturated`, `IsTopologicalLocalization`) and small monomorphism generation
(HTT Proposition 6.2.1.5,
`IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_accessible`) are taken from
`HigherToposTheory.Chapter6.TopologicalStronglySaturated`.

* `isLeftExact_of_isTopologicalLocalization`, `isAccessible_of_isTopologicalLocalization`,
  `isAccessible_and_isLeftExact_of_isTopologicalLocalization` and
  `isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization`: HTT Corollary 6.2.1.6.

Note on hypotheses. Presentability is stated as `κ₀`-accessibility together with small colimits.
Finite limits (HTT Corollary 5.5.2.4 for presentable quasicategories) are an explicit hypothesis of
the left-exactness part. Universal colimits are an explicit hypothesis of the accessibility part:
the printed proof uses Proposition 6.2.1.5, which assumes them, but the printed statement of
Corollary 6.2.1.6 does not.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

/-! ### HTT Corollary 6.2.1.6: Every topological localization is accessible and left exact -/

/-- Left exactness part of **HTT Corollary 6.2.1.6** (via HTT Proposition 6.2.1.1). -/
theorem isLeftExact_of_isTopologicalLocalization {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (L : X ⟶ Y)
    (hFinite : ∀ (A : SSet.{u}) [A.Finite] (p : A ⟶ X), ∃ c, IsInfinityLimit p c)
    (hTop : IsTopologicalLocalization.{u, w} L) :
    IsLeftExact L :=
  (isLeftExact_iff_isPullbackStable_invertedArrows L hFinite hTop.1).2 hTop.2.pullbackStable

/-- Accessibility part of **HTT Corollary 6.2.1.6** (via HTT Proposition 6.2.1.5 and the
accessibility part of HTT Proposition 5.5.4.2(3)). -/
theorem isAccessible_of_isTopologicalLocalization [UnivLE.{w, u}] {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {κ₀ : Cardinal.{w}} (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ₀)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hTop : IsTopologicalStronglySaturated.{u, w} (invertedArrows L)) :
    ∃ κ : Cardinal.{w}, κ₀ ≤ κ ∧
      IsSmallKappaContinuous.{u, w, w} G κ ∧
      IsSmallKappaContinuous.{u, w, w} L κ ∧
      IsSmallKappaContinuous.{u, w, w} (L ≫ G) κ := by
  obtain ⟨S₀, hSmall, hSub, -, hGen⟩ :=
    hTop.exists_small_monomorphism_generators_of_accessible hColim hAcc hUniv
  exact isSmallKappaContinuous_of_isSmallGeneratedStronglySaturated hAdj hG hAcc hColim
    ⟨S₀, hSmall, hSub, hGen⟩

/-- **HTT Corollary 6.2.1.6.** Every topological localization `L : X ⟶ Y` of a presentable
quasicategory `X` (modeled as `κ₀`-accessible with small colimits, together with universal
colimits and finite limits) is left exact and accessible: for any fully faithful right adjoint
`G` of `L`, there exists a regular cardinal `κ ≥ κ₀` at which `G`, `L`, and `L ≫ G` are all
small `κ`-continuous. -/
theorem isAccessible_and_isLeftExact_of_isTopologicalLocalization [UnivLE.{w, u}]
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {κ₀ : Cardinal.{w}} (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ₀)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hFinite : ∀ (A : SSet.{u}) [A.Finite] (p : A ⟶ X), ∃ c, IsInfinityLimit p c)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hTop : IsTopologicalLocalization.{u, w} L) :
    IsLeftExact L ∧
      ∃ κ : Cardinal.{w}, κ₀ ≤ κ ∧
        IsSmallKappaContinuous.{u, w, w} G κ ∧
        IsSmallKappaContinuous.{u, w, w} L κ ∧
        IsSmallKappaContinuous.{u, w, w} (L ≫ G) κ :=
  ⟨isLeftExact_of_isTopologicalLocalization L hFinite hTop,
    isAccessible_of_isTopologicalLocalization hAdj hG hAcc hColim hUniv hTop.2⟩

/-- **HTT Corollary 6.2.1.6** (`IsKappaContinuousOfSize` variant, matching the accessibility
predicate used in `IsInfinityTopos`). -/
theorem isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization [UnivLE.{w, u}]
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (L : X ⟶ Y)
    {κ₀ : Cardinal.{w}} (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ₀)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hFinite : ∀ (A : SSet.{u}) [A.Finite] (p : A ⟶ X), ∃ c, IsInfinityLimit p c)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (hTop : IsTopologicalLocalization.{u, w} L) :
    IsLeftExact L ∧
      ∃ (G : Y ⟶ X), IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        ∃ κ : Cardinal.{w}, κ₀ ≤ κ ∧ IsKappaContinuousOfSize.{w, u} (L ≫ G) κ := by
  obtain ⟨G, hAdj, hG⟩ := hTop.1
  obtain ⟨hLex, κ, hle, _, _, hLG⟩ :=
    isAccessible_and_isLeftExact_of_isTopologicalLocalization hAdj hG hAcc hColim hFinite hUniv hTop
  exact ⟨hLex, G, hAdj, hG, κ, hle, hLG.toIsKappaContinuousOfSize⟩

end

end HigherToposTheory
