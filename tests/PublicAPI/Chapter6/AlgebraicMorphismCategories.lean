module

import HigherToposTheory

open HigherToposTheory

-- AlgebraicMorphismCategories
example : List Lean.Name :=
  [``funInverseImages, ``mem_funInverseImages_symm_iff_exists_rightAdjoint_and_isLeftExact,
    ``algebraicMorphisms, ``funInverseImages_eq_algebraicMorphisms,
    ``InfinityToposIsSemitopos.isInfinityTopos_presheaves, ``isAlgebraicMorphismMap_presheaves_iff,
    ``isLeftExact_yoneda, ``admitsFiniteColimits_presheaves_op, ``algebraicYonedaRestriction,
    ``categoricalEquivalences_algebraicYonedaRestriction, ``leftExactFunctionSpace]
