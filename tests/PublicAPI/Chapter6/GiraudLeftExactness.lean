module

import HigherToposTheory

open HigherToposTheory

-- GiraudLeftExactness
example : List Lean.Name :=
  [``PresheafAmbient.hasDisjointCoproducts,
    ``PresheafAmbient.isEffectiveGroupoid,
    ``PresheafAmbient.isLeftExact_of_yoneda_of_liftedSpaces,
    ``PresheafAmbient.isLeftExact_of_yoneda_giraud,
    ``PresheafAmbient.isLeftExact_of_yoneda_native]
