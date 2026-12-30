module

import HigherToposTheory

-- Stage cofibrancy and homotopy colimits (HTT A.3.5.9 and A.3.5.10)
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.grothMap,
    ``HigherToposTheory.EnrichedModel.grothUnit,
    ``HigherToposTheory.EnrichedModel.stageNat,
    ``HigherToposTheory.EnrichedModel.grothProjNat,
    ``HigherToposTheory.EnrichedModel.FilteredResolution.trivialFibrations_grothMap,
    ``HigherToposTheory.EnrichedModel.FilteredResolution.stageCofibrancy,
    ``HigherToposTheory.EnrichedModel.FilteredResolution.cofibrantResolutionsExist,
    ``HigherToposTheory.EnrichedModel.FilteredResolution.isHomotopyColimit_localizedCocone,
    ``HigherToposTheory.EnrichedModel.FilteredResolution.isHomotopyColimit_localizedCocone_of_unit]
