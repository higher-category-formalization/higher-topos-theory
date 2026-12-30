module

import HigherToposTheory.Chapter4.LeftConeCofinalReduction

open HigherToposTheory HigherToposTheory.MarkedSSet

example : List Lean.Name :=
  [``isLeftCofinal_simplicialLeftConeFunctor_map,
    ``exists_isLeftCofinal_nerve,
    ``absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal,
    ``exists_nerve_leftConeRestrictionInclusion_iff]
