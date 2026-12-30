module

import HigherToposTheory

-- Restriction of enriched diagrams, as used in the proof of HTT Proposition A.3.6.16
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.DiagramCurrying.restrictFull,
    ``HigherToposTheory.EnrichedModel.DiagramCurrying.restrictFull_comp,
    ``HigherToposTheory.EnrichedModel.DiagramCurrying.component_eHomEquiv_symm,
    ``HigherToposTheory.EnrichedModel.DiagramCurrying.enrichedRestriction,
    ``HigherToposTheory.EnrichedModel.DiagramCurrying.enrichedRestriction_map_projection,
    ``HigherToposTheory.EnrichedModel.DiagramCurrying.enrichedRestriction_comp,
    ``HigherToposTheory.EnrichedModel.DiagramCurrying.enrichedRestriction_id,
    ``HigherToposTheory.EnrichedModel.DiagramCurrying.uncurry_comp_enrichedRestriction,
    ``HigherToposTheory.EnrichedModel.DiagramCurrying.inr_map_uncurryMap]
