module

import HigherToposTheory.Chapter1.ReedyQuillenEquivalences

/-! The single module supplies the comparison lemma, both containments and the comparisons. -/

open HigherToposTheory HigherToposTheory.ReedyCategory

example : List Lean.Name :=
  [``identity_quillenEquivalence_of_cofibrations_le, ``fibrations_le_of_cofibrations_le,
    ``relativeLatchingMap_hasLiftingProperty_of_diagram,
    ``cofibration_relativeLatchingMap_of_projective,
    ``trivialCofibrations_relativeLatchingMap_of_projective,
    ``injectiveCofibrations_of_relativeLatchingMap,
    ``identity_quillenEquivalence_projective_reedy,
    ``identity_quillenEquivalence_reedy_injective,
    ``exists_projective_injective_reedyQuillenEquivalences]
