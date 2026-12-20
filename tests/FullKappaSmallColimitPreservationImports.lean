module

import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation

/-! The narrow import exposes the original-cone comparison and both forms of HTT 4.4.2.7. -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``DiagramDecomposition.exists_cone_over_prefix
  , ``DiagramDecomposition.isColimitDiagram_prefix_iff_nerve
  , ``isColimitDiagram_postcomp_of_preservesKappaSmallCoproducts
  , ``preservesKappaSmallColimits_iff_preservesPushouts_and_preservesKappaSmallCoproducts
  ]
