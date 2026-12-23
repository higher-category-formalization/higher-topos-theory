module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsKappaAccessibleQuasicategory.isKappaAccessibleQuasicategoryInAmbient,
    ``IsKappaAccessibleQuasicategoryInAmbient.isKappaAccessibleQuasicategory,
    ``isKappaAccessibleQuasicategory_iff_inAmbient,
    ``isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory,
    ``isPresentableQuasicategory_iff_isIndPresentableQuasicategory,
    ``isAccessibleQuasicategory_ihom]
