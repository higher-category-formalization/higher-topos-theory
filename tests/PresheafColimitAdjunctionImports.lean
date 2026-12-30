module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``printedYonedaNaturality,
    ``areHomotopic_printedYonedaEmbedding_of_isFullyFaithful,
    ``essSmallSpaces,
    ``spacesValueUniverseLiftToEssSmall,
    ``preservesSmallColimits_spacesValueUniverseLift,
    ``presheavesValueLift,
    ``areHomotopic_printedYonedaEmbedding_ulift,
    ``IsLocallySmallYonedaEmbedding,
    ``locallySmallYonedaEmbedding,
    ``isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding,
    ``areHomotopic_of_isLocallySmallYonedaEmbedding,
    ``areHomotopic_of_yonedaRestriction_colimitPreserving,
    ``areHomotopic_presheafYonedaRestriction,
    ``exists_presheafRestriction_leftAdjoint,
    ``isQuasicategoryLeftAdjoint_presheafPushforward,
    ``isLimitDiagram_printedYonedaPresheaf,
    ``isQuasicategoryLeftAdjoint_of_fullyFaithful,
    ``isQuasicategoryLeftAdjoint_of_uliftFunctor_map,
    ``AdjunctionUnitTransformation.whiskeredLeftExtension,
    ``isQuasicategoryLeftAdjoint_presheafColimitFunctor,
    ``isLeftKan_presheafColimitAdjunction_unit,
    ``presheafColimitAdjunction,
    ``presheafColimitAdjunction_locallySmallYonedaEmbedding]
