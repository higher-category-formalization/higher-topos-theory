module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``isPresentableQuasicategory_tfae,
    ``IsPresentableQuasicategory.hasAccessiblePresheafLocalization,
    ``IsPresentableQuasicategory.hasPresheafLocalization,
    ``IsPresentableQuasicategory.exists_limitDiagram,
    ``IsPresentableQuasicategory.exists_final]
