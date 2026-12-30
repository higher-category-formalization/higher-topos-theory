module

import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
import HigherToposTheory.Chapter7.HypercompletionInverseImages

/-! The narrow public import exposes the Hilbert-cube proper base change square, the positive
non-hypercomplete proper base change witness, the hypercomplete counterexample sheaf, the failure of
left adjointability on hypercomplete sheaves (HTT Counterexample 6.5.4.2) with the existence of the
left adjoints, and non-hypercompleteness of `Shv(Q)`. -/

open HigherToposTheory

example : List Lean.Name :=
  [``isLeftAdjointableSquare_nonHypercomplete_properBaseChange,
    ``hasCoveringDimLE_unitCube,
    ``hypercompletion_sheavesOfSpace_unitCube_eq_top,
    ``isLeftExact_sheafInverseImage,
    ``isNConnective_sheafInverseImage,
    ``isNConnective_top_sheafInverseImage,
    ``mem_hypercompletion_of_isLimitDiagram,
    ``hypercompleteProperBaseChangeProj_ι,
    ``hypercompleteProperBaseChangeZeroIncl_ι,
    ``hypercompleteProperBaseChangeFiberProj_ι,
    ``hypercompleteProperBaseChangeFiberIncl_ι,
    ``hypercompleteProperBaseChange_square,
    ``GeometricMorphism.exists_inverseImage_hypercompletion,
    ``exists_inverseImage_hypercompleteProperBaseChangeZeroIncl,
    ``exists_inverseImage_hypercompleteProperBaseChangeFiberIncl,
    ``counterexampleSheaf,
    ``mem_hypercompletion_counterexampleSheaf,
    ``isEmpty_sheafSections_counterexampleSheaf,
    ``isNConnective_top_sheafInverseImage_counterexampleSheaf,
    ``exists_hypercomplete_baseChange_not_isIso,
    ``not_isIso_pushPullTransform_hypercompleteProperBaseChange,
    ``not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage,
    ``hypercompletion_sheavesOfSpace_hilbertCube_ne_top]
