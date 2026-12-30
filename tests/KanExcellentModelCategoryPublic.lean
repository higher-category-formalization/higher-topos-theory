module

import HigherToposTheory.Chapter2.CoherentIsomorphismGluing
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory

open HigherToposTheory HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``CoherentIsomorphismGluing.categoricalEquivalences_of_isPushout_forwardEdge,
    ``enrichedWeakEquivalences_kan, ``enrichedCofibrations_kan, ``invertibilityHypothesis_kan,
    ``isStableUnderFilteredColimits_weakEquivalences_kan, ``isExcellentModelCategory_kan]
