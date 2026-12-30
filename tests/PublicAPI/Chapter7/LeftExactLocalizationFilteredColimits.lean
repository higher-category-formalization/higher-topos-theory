module

import HigherToposTheory

-- Left exact filtered colimits in localizations and topoi (HTT 7.3.4.2, 7.3.4.6, 7.3.4.7)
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
