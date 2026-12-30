module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedFibrations

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``liftWithOriginalObjectLabels, ``cofibrations_eq_enrichedCofibrations, ``isCofibrant_point,
    ``trivialCofibration_walkingArrowMap, ``hasHomFibrations_of_fibration,
    ``hasEquivalenceLifts_of_fibration, ``isLocalFibration_of_fibration, ``normalizeIsoOverBase,
    ``fibration_iff_isLocalFibration, ``terminalEnrichment, ``terminalEnrichedCat,
    ``terminalCollapse, ``terminalEnrichedCat_isTerminal, ``terminalEnrichedCat_isLocallyFibrant,
    ``isLocallyFibrant_iff_hasHomFibrations_terminalCollapse,
    ``hasEquivalenceLifts_terminalCollapse,
    ``isLocallyFibrant_iff_isLocalFibration_terminalCollapse, ``isFibrant_iff_isLocallyFibrant,
    ``IsExcellentModelCategory.fibration_iff_isLocalFibration,
    ``IsExcellentModelCategory.isFibrant_iff_isLocallyFibrant,
    ``IsExcellentModelCategory.isFibrant_of_isLocallyFibrant,
    ``IsExcellentModelCategory.monoidalModelPushoutProduct,
    ``IsExcellentModelCategory.fibration_iff_isLocalFibration_derived,
    ``ObjectFirst.rectifyAdjoinedLabels]
