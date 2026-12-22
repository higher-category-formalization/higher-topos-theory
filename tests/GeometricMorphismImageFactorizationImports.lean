module

import HigherToposTheory.Chapter6.GeometricMorphismImageFactorization

/-!
The module on the factorization through the image gives its public names. The functor to the image
composes with the inclusion to the inverse image by `simp`.
-/

open CategoryTheory HigherToposTheory

universe u

example : List Lean.Name :=
  [``GeometricMorphism.quasicategory_image, ``GeometricMorphism.isInfinityTopos_image,
    ``GeometricMorphism.isFullyFaithful_image_ι, ``GeometricMorphism.admitsSmallColimits_image,
    ``GeometricMorphism.admitsFiniteColimits_op_image,
    ``GeometricMorphism.preservesSmallColimits_image_ι, ``GeometricMorphism.isLeftExact_image_ι,
    ``GeometricMorphism.preservesSmallColimits_toImage, ``GeometricMorphism.isLeftExact_toImage,
    ``GeometricMorphism.imageObjects_eq_of_isFullyFaithful,
    ``GeometricMorphism.imageObjects_eq_essentialImageProperty,
    ``GeometricMorphism.exists_equivalence_image,
    ``GeometricMorphism.isAlgebraic_iff_categoricalEquivalences,
    ``GeometricMorphism.exists_factorization_of_isInfinityTopos]

example {X Y W : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} X Y) (k : W ⟶ Y) :
    (k ≫ π.toImage) ≫ π.image.ι = k ≫ π.inverseImage := by
  simp
