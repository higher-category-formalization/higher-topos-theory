module

import HigherToposTheory.Chapter5.ClassifiedRightExactness

/-!
Narrow-import check for HTT Remark 5.3.2.11. This file is itself a module, so it sees only what
`HigherToposTheory.Chapter5.ClassifiedRightExactness` exports publicly.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u v

example : List Lean.Name :=
  [``isColimitDiagram_comp_of_isKappaFiltered_classified,
    ``IsKappaRightExact.isKappaFiltered_classified,
    ``isKappaRightExact_iff_isKappaFiltered_classified,
    ``exists_isFinal_spaces_op,
    ``rightFibrationClassifier,
    ``exists_equivalence_rightFibrationClassifier,
    ``isKappaFiltered_rightFibrationClassifier_iff,
    ``not_isKappaRightExact_classifier_pointOvercategory,
    ``exists_isKappaFiltered_not_isKappaRightExact_classifier]

-- No functor from the discrete category on two points to the opposite of spaces is right exact.
example (F : nerve (PUnit.{u + 2} ⊕ PUnit.{u + 2}) ⟶ spaces.{u}.op) {κ : Cardinal.{v}} :
    ¬ IsKappaRightExact F κ := fun hF ↦
  not_isKappaFiltered_nerve_twoPoints hF.2.2.1 hF.isKappaFiltered_source_of_spaces
