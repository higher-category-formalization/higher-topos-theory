module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

example : List Lean.Name :=
  [``areHomotopic_of_forall_isIso, ``AdjunctionUnitTransformation.isIso_component,
    ``IsQuasicategoryLeftAdjoint.categoricalEquivalences_left,
    ``categoricalEquivalences_of_isAssociatedLeft, ``weakEquivalence_of_cocartesianCylinder,
    ``ModelStructureChange.isEquivalence_leftDerived,
    ``ModelStructureChange.exists_nerve_equivalence_and_weakEquivalence_of_modelStructures,
    ``ModelStructureChange.exists_nerve_equivalence_of_modelStructures,
    ``ModelStructureChange.categoricalEquivalences_restriction_iff]
