module

import HigherToposTheory

-- PresheafRightFibrationModel (HTT Proposition 5.1.1.1, the map g)
example : List Lean.Name :=
  [``HigherToposTheory.PresheafModels.sliceEnrichedOrdinaryCategory,
    ``HigherToposTheory.PresheafModels.sliceTensor,
    ``HigherToposTheory.PresheafModels.sliceCotensor,
    ``HigherToposTheory.PresheafModels.sliceTensorCotensorData,
    ``HigherToposTheory.PresheafModels.contravariantModelCategory,
    ``HigherToposTheory.PresheafModels.sliceTensorCotensor_isModelCompatible,
    ``HigherToposTheory.PresheafModels.isSimplicialModelCategory_contravariant,
    ``HigherToposTheory.PresheafModels.contravariant_isCofibrant,
    ``HigherToposTheory.PresheafModels.bifibrant_iff_isRightFibration,
    ``HigherToposTheory.PresheafModels.bifibrantObjects_eq_rightFibrations,
    ``HigherToposTheory.PresheafModels.unstraighteningEnrichedUnderlyingIso,
    ``HigherToposTheory.PresheafModels.straighteningEnrichedAdjunction,
    ``HigherToposTheory.PresheafModels.isQuillenAdjunction_straighteningEnriched,
    ``HigherToposTheory.PresheafModels.straighteningEnriched_weakEquivalenceCriterion,
    ``HigherToposTheory.PresheafModels.presheafToRightFibrationNerveMap,
    ``HigherToposTheory.PresheafModels.presheafToRightFibrationNerveMap_isCategoricalEquivalence]
