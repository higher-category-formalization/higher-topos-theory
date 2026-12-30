module

import HigherToposTheory.Chapter7.LeftExactLocalizationFilteredColimits

/-! Narrow-import regression test for
`HigherToposTheory.Chapter7.LeftExactLocalizationFilteredColimits`. -/

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.FunctorFilteredColimits

universe u v

/-- Multi-step narrow-import check: transferring `IsPresentableWithLeftExactFilteredColimits`
along a categorical equivalence and lifting one universe step yields
`HasLeftExactFilteredColimits` in the target. -/
example {C D : SSet.{max u v}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D}
    (he : categoricalEquivalences e) (hLim : AdmitsFiniteColimits C.op)
    (h : IsPresentableWithLeftExactFilteredColimits.{u, max u v} C) :
    HasLeftExactFilteredColimits.{max u v + 1, u}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj D) :=
  (h.of_categoricalEquivalences he hLim).hasLeftExactFilteredColimits.ulift

/-- Multi-step narrow-import check: every finite `n`-topos at ambient universe `u + 1` satisfies
`IsPresentableWithLeftExactFilteredColimits`, and lifting one universe step preserves both
`IsPresentableWithLeftExactFilteredColimits` and `HasLeftExactFilteredColimits`. -/
example {n : ℕ} {X : SSet.{u + 1}} (hX : IsNTopos.{u, u + 1} n X) :
    IsPresentableWithLeftExactFilteredColimits.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) ∧
    HasLeftExactFilteredColimits.{u + 2, u}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) := by
  let : X.Quasicategory := hX.quasicategory
  have h0 := hX.isPresentableWithLeftExactFilteredColimits
  exact ⟨h0.ulift.{u, u + 1} hX.admitsFiniteColimits_op,
    h0.hasLeftExactFilteredColimits.ulift.{u, u + 1, u + 2}⟩

example : List Lean.Name := [
  ``HigherToposTheory.FunctorFilteredColimits.IsPresentableWithLeftExactFilteredColimits,
  ``HigherToposTheory.FunctorFilteredColimits.IsPresentableWithLeftExactFilteredColimits.hasLeftExactFilteredColimits,
  ``HigherToposTheory.FunctorFilteredColimits.filteredColimitsAreLeftExact_iff_hasLeftExactFilteredColimits,
  ``HigherToposTheory.FunctorFilteredColimits.HasLeftExactFilteredColimits.ulift,
  ``HigherToposTheory.FunctorFilteredColimits.FilteredColimitsAreLeftExact.ulift,
  ``HigherToposTheory.FunctorFilteredColimits.IsPresentableWithLeftExactFilteredColimits.ulift,
  ``HigherToposTheory.FunctorFilteredColimits.IsPresentableWithLeftExactFilteredColimits.of_categoricalEquivalences,
  ``HigherToposTheory.FunctorFilteredColimits.areHomotopic_colimitFunctor_localization,
  ``HigherToposTheory.FunctorFilteredColimits.LeftExactColimit.exists_localization,
  ``HigherToposTheory.FunctorFilteredColimits.HasLeftExactFilteredColimits.of_leftExactLocalization,
  ``HigherToposTheory.FunctorFilteredColimits.FilteredColimitsAreLeftExact.of_leftExactLocalization,
  ``HigherToposTheory.FunctorFilteredColimits.IsLocalizationFunctor.hasLeftExactFilteredColimits,
  ``HigherToposTheory.FunctorFilteredColimits.IsLocalizationFunctor.filteredColimitsAreLeftExact,
  ``HigherToposTheory.FunctorFilteredColimits.HasLeftExactFilteredColimits.fullVertexImage_of_leftExactLocalization,
  ``HigherToposTheory.FunctorFilteredColimits.FilteredColimitsAreLeftExact.fullVertexImage_of_leftExactLocalization,
  ``HigherToposTheory.FunctorFilteredColimits.HasLeftExactFilteredColimits.of_categoricalEquivalences,
  ``HigherToposTheory.FunctorFilteredColimits.FilteredColimitsAreLeftExact.of_categoricalEquivalences,
  ``HigherToposTheory.IsNTopos.hasLeftExactFilteredColimits,
  ``HigherToposTheory.IsNTopos.filteredColimitsAreLeftExact,
  ``HigherToposTheory.IsNTopos.isPresentableQuasicategory,
  ``HigherToposTheory.IsNTopos.isPresentableWithLeftExactFilteredColimits,
  ``HigherToposTheory.IsInfinityTopos.isPresentableWithLeftExactFilteredColimits]
