module

import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms

/-!
The module on algebraic geometric morphisms gives its public names and those on stable full
subcategories. `IsAlgebraic` and `IsStableUnderFiniteLimits` unfold: an algebraic morphism has the
full image, and the whole ∞-category is stable under finite limits.
-/

open CategoryTheory HigherToposTheory SSet

universe u v

example : List Lean.Name :=
  [``IsStableUnderFiniteLimits, ``isStableUnderSmallColimits_iff,
    ``IsStableUnderSmallColimits.comap, ``IsStableUnderFiniteLimits.comap,
    ``IsStableUnderFiniteLimits.prop_of_isPullbackSquare, ``IsStableUnderFiniteLimits.exists_lift,
    ``IsStableUnderFiniteLimits.isLimitDiagram_comp_ι_iff,
    ``IsStableUnderSmallColimits.isColimitDiagram_comp_ι_iff,
    ``isStableUnderFiniteLimits_essentialImageProperty, ``GeometricMorphism.imageObjects,
    ``GeometricMorphism.image, ``GeometricMorphism.IsAlgebraic,
    ``GeometricMorphism.isLeast_imageObjects, ``GeometricMorphism.isAlgebraic_iff_forall,
    ``GeometricMorphism.isAlgebraic_of_essSurj,
    ``GeometricMorphism.isAlgebraic_of_isFullyFaithful_pushforward,
    ``GeometricMorphism.IsAlgebraic.comp, ``GeometricMorphism.IsAlgebraic.of_comp,
    ``IsEtaleInverseImage.prop_of_isStableUnderFiniteLimits,
    ``GeometricMorphism.IsEtale.isAlgebraic]

example {X Y : SSet.{max (u + 1) v}} {π : GeometricMorphism.{u, v} X Y} (h : π.IsAlgebraic) :
    fullSubcategory X π.imageObjects = ⊤ :=
  h

example {C : SSet.{v}} : IsStableUnderFiniteLimits (⊤ : ObjectProperty C.HomotopyCategory) :=
  fun _ _ _ _ _ ↦ trivial
