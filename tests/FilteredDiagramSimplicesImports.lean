module

import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.FilteredGeometricColimits

example : List Lean.Name := [
  ``HigherToposTheory.isWeaklyContractible_nerve_of_isFiltered,
  ``HigherToposTheory.isFiltered_comparisonFiber_of_isColimit,
  ``HigherToposTheory.isCofinal_nerveMap_diagramSimplicesComparison_of_isColimit,
  ``HigherToposTheory.isCofinal_diagramSimplicesLastVertex_of_isColimit,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex_of_isColimit,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_colimMap_of_isFiltered]
