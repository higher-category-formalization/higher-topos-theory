module

import HigherToposTheory

-- EnrichedSiteLocalModel.ArbitraryBaseTransfer
example : List Lean.Name :=
  [ ``HigherToposTheory.EnrichedSiteLocalModel.isEquivalence_componentFunctor_of_bergner,
    ``HigherToposTheory.EnrichedSiteLocalModel.componentCategoryEquivOfBergner,
    ``HigherToposTheory.EnrichedSiteLocalModel.componentCategoryEquivOfBergner_functor,
    ``HigherToposTheory.EnrichedSiteLocalModel.sieve_pullback_mem_iff_of_isIso,
    ``HigherToposTheory.EnrichedSiteLocalModel.transportTopology,
    ``HigherToposTheory.EnrichedSiteLocalModel.mem_transportTopology_obj_iff,
    ``HigherToposTheory.EnrichedSiteLocalModel.transportTopology_eq_of_obj_iff,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_bergnerFibrantReplacement,
    ``HigherToposTheory.EnrichedSiteLocalModel.vertexFunctor,
    ``HigherToposTheory.EnrichedSiteLocalModel.vertexFunctor_obj,
    ``HigherToposTheory.EnrichedSiteLocalModel.vertexFunctor_map,
    ``HigherToposTheory.EnrichedSiteLocalModel.vertexToComponentFunctor_comp_componentFunctor,
    ``HigherToposTheory.EnrichedSiteLocalModel.diagramDegreeZeroRestriction_restriction_map,
    ``HigherToposTheory.EnrichedSiteLocalModel.restriction_diagramLocalWeakEquivalences_iff,
    ``HigherToposTheory.EnrichedSiteLocalModel.isLeftProper_simplicialDiagramProjectiveModel,
    ``HigherToposTheory.EnrichedSiteLocalModel.isQuillenEquivalence_extensionLeft_projective,
    ``HigherToposTheory.EnrichedSiteLocalModel.isQuillenAdjunction_extensionLeft_local,
    ``HigherToposTheory.EnrichedSiteLocalModel.isQuillenEquivalence_extensionLeft_local,
    ``HigherToposTheory.EnrichedSiteLocalModel.restrictionEnriched,
    ``HigherToposTheory.EnrichedSiteLocalModel.restrictionEnriched_obj,
    ``HigherToposTheory.EnrichedSiteLocalModel.restrictionEnriched_forget_eq,
    ``HigherToposTheory.EnrichedSiteLocalModel.restrictionCotensorIso,
    ``HigherToposTheory.EnrichedSiteLocalModel.restrictionCotensorIso_hom_component,
    ``HigherToposTheory.EnrichedSiteLocalModel.extensionLeftForget,
    ``HigherToposTheory.EnrichedSiteLocalModel.extensionLeftForgetAdjunction,
    ``HigherToposTheory.EnrichedSiteLocalModel.isIso_enrichedAdjunctionHom_extensionLeft,
    ``HigherToposTheory.EnrichedSiteLocalModel.extensionLeftEnrichedAdjunction,
    ``HigherToposTheory.EnrichedSiteLocalModel.bifibrantCategoryNerveIsoDiagramBifibrantNerve,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_categoricalEquivalence_localDiagramBifibrantNerve_of_dkEquivalence,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_categoricalEquivalence_localSubcategory_of_dkEquivalence,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_bergnerFibrantReplacement_localDiagramBifibrantNerve_equivalence,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_categoricalEquivalence_hypercompletion_arbitraryBase ]
