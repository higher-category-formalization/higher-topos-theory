module

import HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.EnrichedModel.isHomotopyLimit_whisker_of_equivalence_lift
  , ``HigherToposTheory.EnrichedModel.isHomotopyLimit_whiskerEquiv_lift_iff
  , ``HigherToposTheory.EnrichedModel.exists_isHomotopyLimit_stable_cardinalFiltered_of_smallRank
  , ``HigherToposTheory.EnrichedModel.exists_isHomotopyLimit_topCone_stable_of_smallRank
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.isCardinalLocallyPresentable_target
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.isCardinalLocallyPresentable_source
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.isCardinalPresentable_obj
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.essImage_closedUnderSmallColimits
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.mem_essImage_of_isCardinalPresentable
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.isCardinalPresentable_of_obj
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.mem_essImage_mapArrow_of_isCardinalPresentable
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.small_hom_of_mem_essImage
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.mem_essImage_smallObject_Z
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.mem_essImage_smallObject_Z_of_epi
  , ``HigherToposTheory.EnrichedModel.fullyFaithful_changeBaseLift
  , ``HigherToposTheory.EnrichedModel.changeBaseLift_pointIso
  , ``HigherToposTheory.EnrichedModel.changeBaseLift_emptyIso
  , ``HigherToposTheory.EnrichedModel.changeBaseLift_addObject_arrowIso
  , ``HigherToposTheory.EnrichedModel.changeBaseLift_walkingArrowIso
  , ``HigherToposTheory.EnrichedModel.changeBaseLift_walkingArrowMap_arrowIso
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.liftEnriched
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.preservesColimit_coyoneda_of_small
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.isCardinalPresentable_obj_at_source_rank
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.isStrongGenerator_map
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.exists_core_of_source_rank
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.enrichedWeakEquivalences_imagePresentation
  , ``HigherToposTheory.EnrichedModel.SharedSmallCore.exists_smallPresentable_trivialGenerators_enrichedCat_of_source_rank
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.preservesColimits
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.preserves_cofibrations
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.preserves_trivialCofibrations
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.fibrations_map_iff
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.trivialFibrations_map_iff
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.weakEquivalences_map_iff
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.isFibrant_map
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.mapCylinder
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.isVeryGood_mapCylinder
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.map_inverts_weakEquivalences
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.localizedMap
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.localizedMapIso
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.localizedMap_map_bijective
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.cofibrations_changeBaseLift
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.enrichedWeakEquivalences_changeBaseLift_iff
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.exists_smallPresentable_trivialGenerators_enrichedCat
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.exists_small_stabilityCardinal
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.exists_uniform_small_stabilityCardinal_of_core_bound
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.exists_uniform_small_stabilityCardinal
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.largeLocalizedDiagram_isHomotopyLimit
  , ``HigherToposTheory.EnrichedModel.CompatibleModelEnlargement.largeLocalizedDiagram_isHomotopyLimit_of_interval
  ]
