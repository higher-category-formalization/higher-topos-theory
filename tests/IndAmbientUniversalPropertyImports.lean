module

import HigherToposTheory.Chapter5.IndAmbientUniversalProperty

open HigherToposTheory.IndAmbient

example : List Lean.Name :=
  [``ambientInd, ``ambientYoneda, ``densityToAmbientComma, ``densityToAmbientComma_projection,
   ``densityToAmbientComma_evaluation, ``ambientComma_apex, ``ambientComma_small,
   ``ambientComma_filtered, ``isColimitDiagram_ambientComma,
   ``exists_isPointwiseLeftKan, ``isPointwiseLeftKan_iff_preservesColimits,
   ``categoricalEquivalences_yonedaRestriction, ``yonedaRestriction_eq, ``yonedaRestriction_naturality]
