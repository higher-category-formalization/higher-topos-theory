module

import HigherToposTheory

/-! Public import checks for HTT Lemma 5.4.7.2 at an ambient universe. -/

example : List Lean.Name :=
  [``HigherToposTheory.AccessibleProducts.isKappaAccessibleQuasicategory_pi_ambient,
   ``HigherToposTheory.AccessibleProducts.isAccessibleQuasicategory_pi_ambient]
