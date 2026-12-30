module

import HigherToposTheory

-- CartesianSectionColimitBaseChange (HTT 6.3.3.6 over an arbitrary simplicial set)
example : List Lean.Name :=
  [``HigherToposTheory.isPRelativeColimitDiagram_of_isCartesianSection,
    ``HigherToposTheory.isRelativeColimitDiagram_of_isCartesianEquivalence,
    ``HigherToposTheory.isRelativeColimitDiagram_of_retract,
    ``HigherToposTheory.isRelativeColimitDiagram_comp_of_trivialKanFibrations,
    ``HigherToposTheory.categoricalEquivalences_cartesianConeSectionRestriction_of_pullback]
