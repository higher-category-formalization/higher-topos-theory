module

import HigherToposTheory

/-! Public import checks for accessibility through a compact generator and through an Ind-presentation. -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.isKappaAccessibleQuasicategory_iff_inAmbient,
   ``HigherToposTheory.isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory,
   ``HigherToposTheory.isAccessibleQuasicategory_ihom]
