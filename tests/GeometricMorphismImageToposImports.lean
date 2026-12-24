module

import HigherToposTheory.Chapter7.GeometricMorphismImageTopos

/-!
The module on the image of a geometric morphism gives its public names and those of the module on
the factorization through the image.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``GeometricMorphism.image_isInfinityTopos,
    ``GeometricMorphism.exists_factorization,
    ``GeometricMorphism.isLeftExact_image_ι,
    ``GeometricMorphism.preservesSmallColimits_image_ι]
