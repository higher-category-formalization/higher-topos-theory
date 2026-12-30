module

import HigherToposTheory

open HigherToposTheory.ProjectiveYoneda

example : List Lean.Name :=
  [``realizationYonedaCylinder, ``realizationYonedaCylinder_isCocartesian,
    ``realizationDerivedYoneda_areHomotopic, ``areHomotopic_realizationDerived_of_generators,
    ``areHomotopic_realizationDerived_comp_of_generators]
