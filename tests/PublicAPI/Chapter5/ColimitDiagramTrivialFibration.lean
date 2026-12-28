module

import HigherToposTheory

open HigherToposTheory

-- Restriction of colimit diagrams to their bases is a trivial Kan fibration (HTT §5.3.3)
example : List Lean.Name := [
  ``isClosedUnderIsomorphisms_isColimitDiagram,
  ``categoricalFibrations_colimitDiagrams_ι,
  ``categoricalFibrations_colimitDiagramRestriction,
  ``trivialKanFibrations_colimitDiagramRestriction,
  ``IsKappaClosed.trivialKanFibrations_colimitDiagramRestriction,
  ``IsKappaClosed.exists_colimitDiagramSection,
  ``trivialKanFibrations_colimitDiagramSections,
  ``IsKappaClosed.trivialKanFibrations_colimitDiagramSections]
