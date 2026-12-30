module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``RelativeNerve.constantValue,
    ``RelativeNerve.constantPair,
    ``RelativeNerve.constantPair_projection,
    ``RelativeNerve.constantPair_value,
    ``RelativeNerve.constantSections,
    ``RelativeNerve.constantSectionMap,
    ``RelativeNerve.constantSectionInverse,
    ``RelativeNerve.constantSectionIso,
    ``RelativeNerve.constantSectionIso_diagonal,
    ``RelativeNerve.constantDiagramMap_isIso_of_subsingleton]
