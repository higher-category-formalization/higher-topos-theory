module

import HigherToposTheory

-- LTopSubcategory
example : List Lean.Name := [
  ``HigherToposTheory.IsLTopMorphism,
  ``HigherToposTheory.LTop,
  ``HigherToposTheory.quasicategory_LTop,
  ``HigherToposTheory.mem_LTop_vertex_iff,
  ``HigherToposTheory.mem_LTop_edge_iff,
  ``HigherToposTheory.isLimitDiagram_LTop_of_detection]
