module

public import HigherToposTheory.Chapter6.GeometricMorphismImageFactorization
import HigherToposTheory.Chapter6.ColimitStableSubcategoryTopoi
import HigherToposTheory.Chapter7.GeometricMorphismImagePresentable

/-!
# The image of a geometric morphism is an ∞-topos

Let `f : X ⟶ Z` be a geometric morphism of ∞-topoi and let `Y ⊆ X` be its image. This file completes
the proof of [HTT Proposition
6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653):

* `GeometricMorphism.image_isInfinityTopos`: `Y` is an ∞-topos.
* `GeometricMorphism.exists_factorization`: `f` is the composite of geometric morphisms
  `g : X ⟶ Y` and `h : Y ⟶ Z`, where `g^*` is the inclusion of `Y`, which is fully faithful, and `h`
  is algebraic.

The inclusion `Y ⊆ X` is left exact and preserves small colimits by
`GeometricMorphism.isLeftExact_image_ι` and `GeometricMorphism.preservesSmallColimits_image_ι`.

## The proof

`Y` is presentable by `GeometricMorphism.isPresentableQuasicategory_image`. The source concludes
with the axioms of Giraud ([HTT Theorem
6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)). Here an ∞-topos is an accessible
left exact localization of an ∞-category of presheaves, and Giraud's theorem is not used: by
`IsInfinityTopos.fullSubcategory_of_isPresentableQuasicategory`, every presentable full subcategory
of an ∞-topos which is stable under small colimits and finite limits is such a localization.
-/

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory

namespace GeometricMorphism

variable {X Z : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Z)

/-- **[HTT Proposition 6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653).** The
image of a geometric morphism of ∞-topoi is an ∞-topos. -/
theorem image_isInfinityTopos : IsInfinityTopos.{u, u + 1} (f.image : SSet.{u + 1}) :=
  f.sourceTopos.fullSubcategory_of_isPresentableQuasicategory
    f.isStableUnderSmallColimits_imageObjects f.isStableUnderFiniteLimits_imageObjects
    f.isPresentableQuasicategory_image

/-- **[HTT Proposition 6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653).** Every
geometric morphism `f : X ⟶ Z` is a composite of geometric morphisms `g` from `X` to the image of
`f` and `h` from the image to `Z`, where `g^*` is the inclusion of the image, which is fully
faithful, and `h` is algebraic. The inverse image of the composite is equal to `f^*`, and its
pushforward is homotopic to `f_*`. -/
theorem exists_factorization :
    ∃ (g : GeometricMorphism.{u, u + 1} X f.image) (h : GeometricMorphism.{u, u + 1} f.image Z),
      g.inverseImage = f.image.ι ∧ h.inverseImage = f.toImage ∧
        (g.comp h).inverseImage = f.inverseImage ∧
          AreHomotopic (g.comp h).pushforward f.pushforward ∧
            SimplicialMap.IsFullyFaithful g.inverseImage ∧ h.IsAlgebraic := by
  obtain ⟨g, h, hg, hh, h₁, h₂, h₃⟩ :=
    f.exists_factorization_of_isInfinityTopos f.image_isInfinityTopos
  exact ⟨g, h, hg, hh, h₁, h₂, hg ▸ f.isFullyFaithful_image_ι, h₃⟩

end GeometricMorphism

end HigherToposTheory
