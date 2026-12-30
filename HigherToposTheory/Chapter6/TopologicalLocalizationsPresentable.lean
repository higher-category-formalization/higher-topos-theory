module

public import HigherToposTheory.Chapter5.PresentableSmallLimits
public import HigherToposTheory.Chapter6.PresentableFullSubcategories
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter6.TopologicalLocalizations

/-!
# Topological localizations of presentable quasicategories

This module states
[HTT Corollary 6.2.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=595)
(April 9, 2017, printed p. 577) for the Book's presentability predicate
`IsPresentableQuasicategory` (HTT Definition 5.5.0.1): every topological localization
`L : X ⟶ Y` of a presentable quasicategory `X` is accessible and left exact.

* `IsPresentableQuasicategory.isLeftExact_of_isTopologicalLocalization`: the left-exactness part,
  with no further hypothesis. Finite limits in `X` come from HTT Corollary 5.5.2.4
  (`IsPresentableQuasicategory.exists_limitDiagram`).
* `IsPresentableQuasicategory.isAccessible_of_isTopologicalLocalization`: the accessibility part,
  assuming in addition that small colimits in `X` are universal.
* `IsPresentableQuasicategory.isAccessible_and_isLeftExact_of_isTopologicalLocalization` and
  `IsPresentableQuasicategory.isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization`:
  both parts together.
* `IsInfinityTopos.isAccessible_and_isLeftExact_of_isTopologicalLocalization`: the full statement
  for an ∞-topos `X`, where colimits are universal, with no further hypothesis.

Note on hypotheses. The printed proof of the accessibility part uses HTT Proposition 6.2.1.5,
which assumes that colimits in `X` are universal; the printed statement of Corollary 6.2.1.6 does
not assume it. The accessibility part here keeps universality of small colimits as a hypothesis.
The left-exactness part (via HTT Proposition 6.2.1.1) does not use it.

The earlier forms in `HigherToposTheory.Chapter6.TopologicalLocalizations`, which take
`κ₀`-accessibility, small colimits and finite limits as separate hypotheses, are unchanged.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Finite limits in a presentable quasicategory, in the form used by the left-exactness part of
HTT Corollary 6.2.1.6 (from HTT Corollary 5.5.2.4). -/
theorem IsPresentableQuasicategory.exists_isInfinityLimit_of_finite
    {X : SSet.{max (w + 1) v}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    (A : SSet.{max (w + 1) v}) [A.Finite] (p : A ⟶ X) : ∃ c, IsInfinityLimit p c := by
  let : FunctorToTypes.Small.{w} A := fun _ ↦ inferInstance
  obtain ⟨q, hq, hlim⟩ := hX.exists_limitDiagram p
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hlim)⟩

/-- Left exactness part of **HTT Corollary 6.2.1.6**: every topological localization of a
presentable quasicategory is left exact. -/
theorem IsPresentableQuasicategory.isLeftExact_of_isTopologicalLocalization
    {X Y : SSet.{max (w + 1) v}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X) (L : X ⟶ Y)
    (hTop : IsTopologicalLocalization.{max (w + 1) v, w} L) :
    IsLeftExact L :=
  HigherToposTheory.isLeftExact_of_isTopologicalLocalization L
    (fun A _ p ↦ hX.exists_isInfinityLimit_of_finite A p) hTop

/-- Accessibility part of **HTT Corollary 6.2.1.6**, for a presentable quasicategory `X` in which
small colimits are universal (the hypothesis of HTT Proposition 6.2.1.5, which the printed proof
uses): for any fully faithful right adjoint `G` of a topological localization `L`, there is a
small regular cardinal `κ` at which `G`, `L` and `L ≫ G` preserve small `κ`-filtered colimits. -/
theorem IsPresentableQuasicategory.isAccessible_of_isTopologicalLocalization [UnivLE.{w, u}]
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, u} X) (hUniv : HasSmallUniversalColimits.{u, w} X)
    {L : X ⟶ Y} {G : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) (hTop : IsTopologicalLocalization.{u, w} L) :
    ∃ κ : Cardinal.{w},
      IsSmallKappaContinuous.{u, w, w} G κ ∧
      IsSmallKappaContinuous.{u, w, w} L κ ∧
      IsSmallKappaContinuous.{u, w, w} (L ≫ G) κ := by
  obtain ⟨⟨-, κ₀, hAcc⟩, hColim⟩ := hX
  obtain ⟨κ, -, h⟩ :=
    HigherToposTheory.isAccessible_of_isTopologicalLocalization hAdj hG hAcc hColim hUniv hTop.2
  exact ⟨κ, h⟩

/-- **HTT Corollary 6.2.1.6**, for a presentable quasicategory `X` in which small colimits are
universal: a topological localization `L : X ⟶ Y` is left exact, and for any fully faithful right
adjoint `G` of `L` there is a small regular cardinal `κ` at which `G`, `L` and `L ≫ G` preserve
small `κ`-filtered colimits. Universality of colimits is used only for accessibility. -/
theorem IsPresentableQuasicategory.isAccessible_and_isLeftExact_of_isTopologicalLocalization
    {X Y : SSet.{max (w + 1) v}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    (hUniv : HasSmallUniversalColimits.{max (w + 1) v, w} X)
    {L : X ⟶ Y} (hTop : IsTopologicalLocalization.{max (w + 1) v, w} L) :
    IsLeftExact L ∧
      ∀ G : Y ⟶ X, IsQuasicategoryLeftAdjoint L G → SimplicialMap.IsFullyFaithful G →
        ∃ κ : Cardinal.{w},
          IsSmallKappaContinuous.{max (w + 1) v, w, w} G κ ∧
          IsSmallKappaContinuous.{max (w + 1) v, w, w} L κ ∧
          IsSmallKappaContinuous.{max (w + 1) v, w, w} (L ≫ G) κ :=
  ⟨hX.isLeftExact_of_isTopologicalLocalization L hTop, fun _ hAdj hG ↦
    hX.isAccessible_of_isTopologicalLocalization hUniv hAdj hG hTop⟩

/-- **HTT Corollary 6.2.1.6** (`IsKappaContinuousOfSize` variant, matching the accessibility
predicate used in `IsInfinityTopos`), for a presentable quasicategory in which small colimits are
universal. -/
theorem IsPresentableQuasicategory.isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization
    {X Y : SSet.{max (w + 1) v}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    (hUniv : HasSmallUniversalColimits.{max (w + 1) v, w} X)
    {L : X ⟶ Y} (hTop : IsTopologicalLocalization.{max (w + 1) v, w} L) :
    IsLeftExact L ∧
      ∃ G : Y ⟶ X, IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        ∃ κ : Cardinal.{w}, IsKappaContinuousOfSize.{w, max (w + 1) v} (L ≫ G) κ := by
  obtain ⟨hLex, hAcc⟩ := hX.isAccessible_and_isLeftExact_of_isTopologicalLocalization hUniv hTop
  obtain ⟨G, hAdj, hG⟩ := hTop.1
  obtain ⟨κ, -, -, hLG⟩ := hAcc G hAdj hG
  exact ⟨hLex, G, hAdj, hG, κ, hLG.toIsKappaContinuousOfSize⟩

/-- **HTT Corollary 6.2.1.6** for an ∞-topos `X`: every topological localization `L : X ⟶ Y` is
left exact and accessible. Here `X` is presentable (`IsInfinityTopos.isPresentableQuasicategory`)
and its small colimits are universal (`IsInfinityTopos.hasSmallUniversalColimits`). -/
theorem IsInfinityTopos.isAccessible_and_isLeftExact_of_isTopologicalLocalization
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {L : X ⟶ Y}
    (hTop : IsTopologicalLocalization.{u + 1, u} L) :
    IsLeftExact L ∧
      ∀ G : Y ⟶ X, IsQuasicategoryLeftAdjoint L G → SimplicialMap.IsFullyFaithful G →
        ∃ κ : Cardinal.{u},
          IsSmallKappaContinuous.{u + 1, u, u} G κ ∧
          IsSmallKappaContinuous.{u + 1, u, u} L κ ∧
          IsSmallKappaContinuous.{u + 1, u, u} (L ≫ G) κ :=
  IsPresentableQuasicategory.isAccessible_and_isLeftExact_of_isTopologicalLocalization.{u, u}
    hX.isPresentableQuasicategory hX.hasSmallUniversalColimits hTop

end

end HigherToposTheory
