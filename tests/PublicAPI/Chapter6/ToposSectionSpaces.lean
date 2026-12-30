module

import HigherToposTheory

-- ToposSectionSpaces (HTT Lemma 6.3.3.2)
example : List Lean.Name := [
  ``HigherToposTheory.isInfinityTopos_sectionSpace_of_isEmpty,
  ``HigherToposTheory.isInfinityTopos_sectionSpace_of_discrete,
  ``HigherToposTheory.isInfinityTopos_sectionSpace_of_trivialization,
  ``HigherToposTheory.isInfinityTopos_sectionSpace_of_pullbackTopos,
  ``HigherToposTheory.isInfinityTopos_sectionSpace_id_of_pullbackTopos]
