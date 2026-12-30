module

import HigherToposTheory

-- HTT Remark 7.1.0.2: paracompactness of geometric realizations, constant-sheaf comparison map
-- for arbitrary spaces, agreement with Theorem 7.1.0.1, and non-bijectivity on the crown
example : List Lean.Name := [
  ``HigherToposTheory.paracompactSpace_of_cwComplex,
  ``HigherToposTheory.paracompactSpace_realization,
  ``HigherToposTheory.constantSheafPullbackGeneral,
  ``HigherToposTheory.isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral,
  ``HigherToposTheory.sheafDirectImage_ulift_comp_projectionToPoint,
  ``HigherToposTheory.constantSheafPullbackComparison,
  ``HigherToposTheory.adj_homEquiv_constantSheafPullbackComparison,
  ``HigherToposTheory.constantSheafPointSectionsMap,
  ``HigherToposTheory.constantSheafGlobalSectionsMap,
  ``HigherToposTheory.constantSheafPointSectionsMap_id,
  ``HigherToposTheory.constantSheafPullbackComparison_comp,
  ``HigherToposTheory.constantSheafPointSectionsMap_comp,
  ``HigherToposTheory.constantSheafGlobalSectionsMap_comp,
  ``HigherToposTheory.constantSheafGlobalSectionsMap_id,
  ``HigherToposTheory.isIso_constantSheafPullbackComparison_snd,
  ``HigherToposTheory.constantSheafPointSectionsMap_eq_of_homotopic,
  ``HigherToposTheory.constantSheafGlobalSectionsMap_eq_of_homotopic,
  ``HigherToposTheory.spacesπ₀_obj_globalSections_directImage,
  ``HigherToposTheory.constantSheafPi0Pullback,
  ``HigherToposTheory.constantSheafPi0Pullback_comp,
  ``HigherToposTheory.nonParacompact_constantSheaf_map_via,
  ``HigherToposTheory.nonParacompact_constantSheaf_map_via_eq_paracompact,
  ``HigherToposTheory.nonParacompact_constantSheaf_map,
  ``HigherToposTheory.nonParacompact_constantSheaf_map_eq_via,
  ``HigherToposTheory.nonParacompact_constantSheaf_map_naturality,
  ``HigherToposTheory.nonParacompact_constantSheaf_map_eq_paracompact,
  ``HigherToposTheory.bijective_nonParacompact_constantSheaf_map_of_paracompact,
  ``HigherToposTheory.adjunctionPullbackOfGlobalSections,
  ``HigherToposTheory.nonParacompact_homotopyClasses_to_pi0_globalSections,
  ``HigherToposTheory.not_t2Space_crown,
  ``HigherToposTheory.not_surjective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown,
  ``HigherToposTheory.not_bijective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown,
  ``HigherToposTheory.not_surjective_nonParacompact_constantSheaf_map_crown,
  ``HigherToposTheory.not_bijective_nonParacompact_constantSheaf_map_crown,
  ``HigherToposTheory.exists_not_bijective_nonParacompact_constantSheaf_map]
