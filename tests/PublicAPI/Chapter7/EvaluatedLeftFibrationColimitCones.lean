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
  ``exists_pointedSpaceColimitConeFamily_extension
]
