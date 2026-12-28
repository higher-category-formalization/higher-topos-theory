module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``pointChartSupport,
  ``spaceWideNeighborhoodIndexCone_pointSupport,
  ``isColimitDiagram_spaceDirectImageReadback_pullback_point,
  ``isColimitDiagram_spaceWideNeighborhoodReadback_saturated,
  ``spaceWideNeighborhoodReadback_base_eq_const_of_subsingleton,
  ``not_isColimitDiagram_spaceDirectImageReadback_of_sections,
  ``isColimitDiagram_spaceDirectImageReadback_pullback_point_all]
