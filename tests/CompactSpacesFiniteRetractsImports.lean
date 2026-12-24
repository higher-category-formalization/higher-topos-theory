module

import HigherToposTheory.Chapter5.FiniteKanComplexLoops

open HigherToposTheory

example : List Lean.Name := [
  ``isCompactObject_spaces_tfae,
  ``isCompactObject_spaces_iff,
  ``exists_finite_subcomplex_isSplitEpi_of_isCompactObject,
  ``isCompactObject_spaces_of_finite,
  ``isCompactObject_spaces_of_retract_finite,
  ``exists_isColimitDiagram_constPoint_of_geometric,
  ``finite_π₀_of_isCompactObject_spaces,
  ``nonempty_retract_toKanHomotopyCategory_iff,
  ``homMk_spacesEdgeOfHom_eq_iff_homotopy,
  ``simplicialLoopCircle,
  ``exists_geometricWeakEquivalence_circleKan,
  ``isCompactObject_circleKan,
  ``isEmpty_retract_circleKan_of_finite_kanComplex]
