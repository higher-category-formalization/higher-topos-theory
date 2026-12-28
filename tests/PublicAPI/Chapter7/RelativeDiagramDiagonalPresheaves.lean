module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``relativeDiagramCoreDiagonalOpEvaluation,
  ``categoricalEquivalences_relativeDiagramCoreDiagonalOpEvaluation,
  ``relativeDiagramCoreDiagonalPresheafRestriction,
  ``categoricalEquivalences_relativeDiagramCoreDiagonalPresheafRestriction,
  ``exists_parameterizedRelativeCoreDiagonal_pointedRestriction,
  ``isColimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff,
  ``isLimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff,
  ``pointwise_isColimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff,
  ``pointwise_isLimitDiagram_relativeDiagramCoreDiagonalPresheafRestriction_iff
]
