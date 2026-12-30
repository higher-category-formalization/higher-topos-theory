module

import HigherToposTheory

-- EnrichedSiteLocalModel.HypercompletionEquivalence
example : List Lean.Name :=
  [ ``HigherToposTheory.EnrichedSiteLocalModel.diagramLocalWeakEquivalence_of_forall_bifibrant_mapping,
    ``HigherToposTheory.EnrichedSiteLocalModel.mem_diagramLocalEquivalenceEdges_iff_forall_isLocal,
    ``HigherToposTheory.EnrichedSiteLocalModel.mem_strictDiagramLocalEdges_iff_forall_isLocal,
    ``HigherToposTheory.EnrichedSiteLocalModel.canonicalProjectiveModel,
    ``HigherToposTheory.EnrichedSiteLocalModel.mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification_unconditional,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_categoricalEquivalence_hypercompletion_enrichedLocalModel_of_projective,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_categoricalEquivalence_hypercompletion_enrichedLocalModel,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_categoricalEquivalence_hypercompletion_arbitraryEnrichedSite,
    ``HigherToposTheory.EnrichedSiteLocalModel.isInfinityTopos_diagramBifibrantNerve_localModel,
    ``HigherToposTheory.EnrichedSiteLocalModel.hypercompletion_diagramBifibrantNerve_localModel_eq_top,
    ``HigherToposTheory.EnrichedSiteLocalModel.exists_enrichedLocalProjectiveModel_hypercompletion ]
