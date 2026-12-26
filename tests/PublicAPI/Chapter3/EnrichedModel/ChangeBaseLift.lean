module

import HigherToposTheory

/-!
# Public API check for `ChangeBaseLift`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.EnrichedModel.liftTransportEnrichment
  , ``HigherToposTheory.EnrichedModel.changeBaseLift
  , ``HigherToposTheory.EnrichedModel.preservesCoproducts_changeBaseLift
  , ``HigherToposTheory.EnrichedModel.preservesCoequalizers_changeBaseLift
  , ``HigherToposTheory.EnrichedModel.preservesColimitsOfSize_changeBaseLift
  , ``HigherToposTheory.EnrichedModel.walkingArrowUnitIso
  , ``HigherToposTheory.EnrichedModel.liftLocalizationInterval
  , ``HigherToposTheory.EnrichedModel.liftLocalizationFamily
  , ``HigherToposTheory.EnrichedModel.changeBaseLift_enrichedLocalizationIso
  ]
