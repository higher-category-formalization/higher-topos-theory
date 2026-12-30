module

import HigherToposTheory

open HigherToposTheory.PresentableUniverseCore

example : List Lean.Name :=
  [``Core, ``inclusion, ``hasColimitsOfShape_core, ``preservesColimitsOfShape_inclusion,
    ``isContinuous, ``toContinuousPresheaves, ``fullyFaithful_toContinuousPresheaves,
    ``preservesColimitsOfShape_toContinuousPresheaves,
    ``isCardinalLocallyPresentable_continuousPresheaves, ``isStrongGenerator_core,
    ``isStrongGenerator_coreImage, ``isCardinalPresentable_coreImage,
    ``preservesColimitsOfShape_coreImage, ``isCardinalFiltered_coreImage,
    ``exists_cardinalFilteredCoreImagePresentation,
    ``preservesColimitsOfSize_toContinuousPresheaves, ``sharedSmallCore, ``sharedSmallCore_rank]
