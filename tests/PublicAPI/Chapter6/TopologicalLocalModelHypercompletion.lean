module

import HigherToposTheory

-- TopologicalLocalModelHypercompletion
example : List Lean.Name :=
  [ ``HigherToposTheory.isEffectiveEpimorphism_map_iso_iff,
    ``HigherToposTheory.isNConnective_map_iso_iff,
    ``HigherToposTheory.mem_infinityConnectiveEdges_comp_iso_iff,
    ``HigherToposTheory.hypercompletion_eq_preimage_of_iso,
    ``HigherToposTheory.hypercompletionIso,
    ``HigherToposTheory.hypercompletionIso_hom_ι,
    ``HigherToposTheory.hypercompletionIso_inv_ι,
    ``HigherToposTheory.hypercompletion_eq_top_iff_of_iso,
    ``HigherToposTheory.hypercompletionSheavesOnSiteIsoSheavesOfSpace,
    ``HigherToposTheory.hypercompletionSheavesOnSiteIsoSheavesOfSpace_hom_ι,
    ``HigherToposTheory.hypercompletionSheavesOnSiteIsoSheavesOfSpace_inv_ι,
    ``HigherToposTheory.hypercompletionSheavesOnSiteIsoSheavesOfSpaceULift,
    ``HigherToposTheory.exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel_compat,
    ``HigherToposTheory.exists_categoricalEquivalence_hypercompletion_sheavesOfSpace_localModel,
    ``HigherToposTheory.exists_topologicalLocalModelStructure_hypercompletion,
    ``HigherToposTheory.exists_topologicalLocalModelStructure_hypercompletion_ulift,
    ``HigherToposTheory.exists_categoricalEquivalence_sheavesOfSpace_localModel_iff_hypercomplete,
    ``HigherToposTheory.not_exists_categoricalEquivalence_sheavesOfSpace_localModel_of_ne_top,
    ``HigherToposTheory.topologicalLocalModel_vs_sheaves_coherent_sequences,
    ``HigherToposTheory.topologicalLocalModel_vs_sheaves_hilbertCube_properBaseChange ]
