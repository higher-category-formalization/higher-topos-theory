module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``parameterVertexInclusion,
  ``isColimitDiagram_evalAtVertex_iff_geometric_of_pointedFamily,
  ``FilteredSpaceColimitConeFamily.of_pointedFamily,
  ``spaceColimitConeFamily,
  ``uncurry_spaceColimitConeFamily_restriction,
  ``isColimitDiagram_spaceColimitConeFamily_evalAtVertex,
  ``spaceColimitConeFamily_apex,
  ``FilteredSpaceColimitConeFamily.of_evaluatedDiagrams,
  ``exists_pointedSpaceColimitConeFamily_extension,
  ``spaceColimitConeFamily_precompose,
  ``exists_spaceColimitConeFamily_reindex,
  ``exists_spaceColimitFunctor_reindex,
  ``exists_pointedSpaceColimitConeFamily_reindex,
  ``exists_pointedSpaceColimitConeFamily_valueChange,
  ``exists_spaceColimitFunctor_laxReindex,
  ``exists_pointedSpaceColimitConeFamily_shapeValueSquare,
  ``spaceColimitReindexingConeFamily,
  ``spaceColimitReindexingConeFamily_ends,
  ``spaceColimitReindexingConeFamily_precompose,
  ``spaceColimitReindexingConeFamily_apex_precompose,
  ``pointedSpaceColimitReindexingTotal,
  ``pointedSpaceColimitReindexingTotalMap,
  ``pointedSpaceColimitReindexingTotalMap_fst,
  ``pointedSpaceColimitReindexingTotalMap_snd,
  ``isPullback_pointedSpaceColimitReindexingTotalMap,
  ``pointedSpaceColimitReindexingTotalMap_id,
  ``pointedSpaceColimitReindexingTotalMap_comp,
  ``exists_pointedSpaceColimitReindexingConeFamily_source,
  ``exists_pointedSpaceColimitReindexingConeFamily_source_precompose
]
