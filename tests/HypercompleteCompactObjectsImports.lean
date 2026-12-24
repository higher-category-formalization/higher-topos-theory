module

import HigherToposTheory.Chapter7.HypercompleteCompactObjects
import HigherToposTheory.Chapter7.HypercompletionInverseImages

/-! The two modules give the inverse image functor on hypercomplete objects and the compact
hypercomplete sheaves on the space of HTT Counterexample 6.5.4.5. -/

open HigherToposTheory

example : List Lean.Name :=
  [``GeometricMorphism.exists_inverseImage_hypercompletion,
    ``isQuasicategoryLeftAdjoint_pre_nerveMap_op_of_ge,
    ``hypercompleteDirectImage,
    ``hypercompleteDirectImage_ι,
    ``exists_inverseImage_hypercompleteDirectImage,
    ``isQuasicategoryLeftAdjoint_hypercompleteDirectImage,
    ``isInitial_of_isCompactObject_hypercompletion_sequences,
    ``isCompactObject_hypercompletion_sequences_iff]
