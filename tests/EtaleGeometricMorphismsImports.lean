module

import HigherToposTheory.Chapter6.EtaleGeometricMorphisms

/-!
The module on étale geometric morphisms gives its public names, and `IsEtaleInverseImage` unfolds:
every right adjoint of the projection of an overcategory is an étale inverse image.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsEtaleInverseImage, ``AdjunctionUnitTransformation.IsAdjunctSquare,
    ``AdjunctionUnitTransformation.AdjunctSquaresPreservePullbacks,
    ``IsEtaleInverseImage.exists_leftAdjoint, ``IsEtaleInverseImage.reflectsIsomorphisms,
    ``IsEtaleInverseImage.adjunctSquaresPreservePullbacks,
    ``AdjunctionUnitTransformation.IsUnit.exists_isAdjunctSquare,
    ``AdjunctionUnitTransformation.isEtaleInverseImage,
    ``AdjunctionUnitTransformation.IsUnit.isEtaleInverseImage_iff,
    ``isEtaleInverseImage_iff_exists_leftAdjoint, ``GeometricMorphism.IsEtale,
    ``GeometricMorphism.isEtale_iff_pushforward, ``GeometricMorphism.isEtale_iff,
    ``IsInfinityTopos.exists_isEtale_slice,
    ``AdjunctionUnitTransformation.AdjunctSquaresPreservePullbacks.isLimitDiagram_productSpan]

example {X : SSet.{u}} (U : (Δ[0] : SSet.{u}) ⟶ X) {g : X ⟶ simplicialOvercategory U}
    (hg : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection U) g) :
    IsEtaleInverseImage g :=
  ⟨U, 𝟙 _, categoricalEquivalences.id_mem _, by rwa [Category.comp_id]⟩
