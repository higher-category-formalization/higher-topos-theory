module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``coneFiberToFatPointSections_restriction,
    ``isColimitDiagram_iff_representableSectionRestriction,
    ``isColimitDiagram_iff_pointedMappingSectionRestriction,
    ``isColimitDiagram_of_geometric_pointedBaseInclusion,
    ``isColimitDiagram_strictKanCoconeNerve_of_geometric]
