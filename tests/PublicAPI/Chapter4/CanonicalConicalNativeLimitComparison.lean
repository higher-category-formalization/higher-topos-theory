module

import HigherToposTheory

open HigherToposTheory.SimplicialPresheaf HigherToposTheory.StrictEnrichedCocone

example : List Lean.Name :=
  [``conicalPresheafAdjunction, ``conicalPresheafLimitIso, ``conicalPresheafLimitIso_projection,
    ``conicalTransformation, ``component_conicalTransformation, ``conicalReplacementMate,
    ``conicalReplacementMate_projection, ``conicalReplacementMate_comp_limitIso,
    ``conicalReplacementMate_weakEquivalence_iff]
