module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Represented diagrams and covariant Yoneda restriction (HTT Lemma 5.5.2.1)
example : List Lean.Name := [
  ``HigherToposTheory.areHomotopic_printedOppositeYonedaRepresentedDiagram,
  ``HigherToposTheory.printedCovariantYonedaRestriction_pointUnder_zigzag,
  ``HigherToposTheory.preservesSmallLimits_printedCovariantYonedaRestriction]
