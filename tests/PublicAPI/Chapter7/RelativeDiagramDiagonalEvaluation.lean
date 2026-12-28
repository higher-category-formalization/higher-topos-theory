module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``relativeDiagramCoreSimplicialDiagram,
  ``relativeDiagramCoreToCotensor,
  ``relativeDiagramCoreDiagonalEvaluation,
  ``relativeDiagramCoreDiagonalEvaluation_comp_app,
  ``relativeDiagramCoreDiagonalProjection,
  ``relativeDiagramCoreDiagonalEvaluation_comp,
  ``exists_diagonalEdge_of_verticalEdge,
  ``exists_diagonalEdge_of_cartesianEdge,
  ``bijective_relativeDiagramCoreDiagonalEvaluation_vertices,
  ``exists_diagonalHorn_cartesianFactorization
]
