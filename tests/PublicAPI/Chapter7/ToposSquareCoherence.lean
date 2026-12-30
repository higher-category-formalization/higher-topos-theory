module

import HigherToposTheory

-- ToposSquareCoherence: pasting and coherence for left-adjointable squares in RTop
example : List Lean.Name :=
  [``HigherToposTheory.ToposSquareCoherence.pushPullTransform_conj_horizontal,
    ``HigherToposTheory.ToposSquareCoherence.isLeftAdjointable_conj_horizontal_iff,
    ``HigherToposTheory.ToposSquareCoherence.isLeftAdjointable_of_paste_vertical_of_isEquivalence_right,
    ``HigherToposTheory.ToposSquareCoherence.toposSquareIso_of_ordinary,
    ``HigherToposTheory.ToposSquareCoherence.isLeftAdjointableToposSquare_outer_of_left_right,
    ``HigherToposTheory.ToposSquareCoherence.isLeftAdjointableToposSquare_left_of_outer_right_equiv,
    ``HigherToposTheory.ToposSquareCoherence.isCoherentToposPrism,
    ``HigherToposTheory.ToposSquareCoherence.toposPrismCoherence,
    ``HigherToposTheory.ToposSquareCoherence.isProperGeometricMorphism_comp_of_hasCompositionGrids]
