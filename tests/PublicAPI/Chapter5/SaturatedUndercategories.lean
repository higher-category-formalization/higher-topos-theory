module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.undercategoryEdgeProp,
  ``HigherToposTheory.undercategoryFullSubcategory,
  ``HigherToposTheory.mem_undercategoryFullSubcategory_vertex,
  ``HigherToposTheory.IsSaturated.undercategory_colimit,
  ``HigherToposTheory.IsSaturated.undercategoryOfEdges_colimit,
  ``HigherToposTheory.IsSaturated.undercategoryFullSubcategory_colimit_range,
  ``HigherToposTheory.IsSaturated.isStableUnderSmallColimits_undercategoryEdgeProp,
  ``HigherToposTheory.admitsSmallColimits_simplicialUndercategory,
  ``HigherToposTheory.IsSaturated.isColimitDiagram_undercategoryFullSubcategory_iff,
  ``HigherToposTheory.IsSaturated.exists_colimitDiagram_undercategoryFullSubcategory,
  ``HigherToposTheory.IsSaturated.admitsSmallColimits_undercategoryFullSubcategory,
  ``HigherToposTheory.IsSaturated.preservesSmallColimits_undercategoryFullSubcategory_ι]
