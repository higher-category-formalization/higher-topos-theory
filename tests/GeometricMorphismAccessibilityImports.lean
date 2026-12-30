module

import HigherToposTheory.Chapter6.GeometricMorphismAccessibility

/-!
The module on the accessibility of the ∞-category of geometric morphisms alone gives its public
names.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``IsInfinityTopos.isIndAccessible_funInverseImages,
    ``IsInfinityTopos.isAccessibleFunctor_funInverseImages_ι]
