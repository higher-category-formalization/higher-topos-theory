module

import HigherToposTheory

open HigherToposTheory.AugmentedParallelPair

example : List Lean.Name :=
  [``positiveToSimplex,
   ``positiveIndexMap_square,
   ``EndpointComma,
   ``endpoint,
   ``cut,
   ``commaFamily,
   ``commaFamily_final,
   ``isCofinal_commaFamily,
   ``commaFamilyToLink,
   ``commaFamilyToLink_projection,
   ``isCofinal_commaFamilyToLink]

example : List Lean.Name :=
  [``commaTransition,
   ``commaTransition_zero,
   ``commaTransition_one,
   ``commaTransition_collapse,
   ``commaTransition_collapse_left,
   ``commaCoproductCocone,
   ``isColimit_commaCoproductCocone,
   ``commaZeroLeg,
   ``commaOneLeg,
   ``extensionTransition,
   ``commaZeroLeg_transition,
   ``commaOneLeg_transition,
   ``commaOneLeg_transition_const]

example : List Lean.Name :=
  [``restrictEndpointCocone,
   ``isCoproductDiagram_restrictEndpointCocone_iff,
   ``restrictEndpointCocone_apex,
   ``restrictEndpointCocone_leg,
   ``commaLinkCollapse,
   ``commaLinkCollapse_projection,
   ``commaLinkCollapse_leg]
