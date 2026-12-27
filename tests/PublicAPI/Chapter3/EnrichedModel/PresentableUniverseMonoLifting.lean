module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.PresentableUniverseCore

example : List Lean.Name :=
  [``hasLiftingProperty_mono_of_effectiveUnions,
    ``hasLiftingProperty_mono_of_effectiveUnions_of_chainColimits,
    ``mono_colimit_desc_of_filtered_chain,
    ``mono_colimit_desc_of_small_chain_colimits,
    ``monomorphisms_stableUnder_cardinalFilteredColimits,
    ``monomorphisms_stableUnderFilteredColimits_continuousPresheaves_of_aleph0,
    ``mem_essImage_of_regularEpi_from_image,
    ``imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions,
    ``imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions_of_core,
    ``imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions_of_smallChains,
    ``imageModelStructure_monomorphisms_le_cofibrations_of_effectiveUnions_of_aleph0]
