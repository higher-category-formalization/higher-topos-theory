module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``PreservesSmallKappaFilteredColimits,
   ``CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits,
   ``IsKappaCompactVertex, ``isKappaCompactVertex_iff_corepresentable,
   ``isKappaCompactVertex_on_image_iff, ``GeneratesUnderSmallKappaFilteredColimits,
   ``HasIndYonedaPresentation, ``exists_indYonedaPresentation_lift,
   ``hasIndYonedaPresentation_of_filteredDensity, ``hasIndYonedaPresentation,
   ``printedInd_isFullyFaithful_of_yoneda, ``printedInd_equivalenceCriterion_of_presentations,
   ``printedInd_equivalenceCriterion,
   ``IsKappaCompactVertex.ulift_of_colimitCone_descent,
   ``IndAmbient.isKappaCompactVertex_lift_iff,
   ``IndAmbient.printedInd_equivalenceCriterion_in_ambient]
