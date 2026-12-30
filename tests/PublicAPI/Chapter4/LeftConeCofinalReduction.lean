module

import HigherToposTheory

-- LeftConeCofinalReduction (HTT Proposition 3.3.4.2, reduction of (2) to nerves)
example : List Lean.Name :=
  [``HigherToposTheory.isLeftCofinal_simplicialLeftConeFunctor_map,
    ``HigherToposTheory.exists_isLeftCofinal_nerve,
    ``HigherToposTheory.MarkedSSet.absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal,
    ``HigherToposTheory.MarkedSSet.exists_nerve_leftConeRestrictionInclusion_iff]
