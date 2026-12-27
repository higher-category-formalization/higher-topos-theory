module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.PresentableUniverseCore

example : List Lean.Name :=
  [``hasLiftingProperty_mono_of_effectiveUnions,
    ``monomorphisms_stableUnder_cardinalFilteredColimits,
    ``mem_essImage_of_regularEpi_from_image,
    ``imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions,
    ``imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions_of_core]
