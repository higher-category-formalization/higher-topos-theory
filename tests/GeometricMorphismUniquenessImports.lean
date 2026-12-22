module

import HigherToposTheory.Chapter6.GeometricMorphismUniqueness

/-!
Import and exposure check for `HigherToposTheory.Chapter6.GeometricMorphismUniqueness` and
`HigherToposTheory.Chapter5.LeftAdjointSpaces`.
-/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

example : List Lean.Name :=
  [``rightAdjointPoint, ``rightAdjointPoint_functor, ``LeftAdjointSpace.functor,
    ``LeftAdjointSpace.isQuasicategoryLeftAdjoint_functor,
    ``LeftAdjointSpace.exists_functor_eq_iff, ``trivialKanFibrations_leftAdjointSpace,
    ``kanComplex_leftAdjointSpace, ``isWeaklyContractible_leftAdjointSpace,
    ``IsQuasicategoryLeftAdjoint.areHomotopic_of_commonRightAdjoint,
    ``AreHomotopic.isQuasicategoryLeftAdjoint_iff_right,
    ``AreHomotopic.isQuasicategoryLeftAdjoint_iff_left, ``IsLeftExact.of_commonRightAdjoint,
    ``GeometricMorphism.InverseImageSpace, ``GeometricMorphism.PushforwardSpace,
    ``GeometricMorphism.exists_inverseImageSpace_functor_eq_iff,
    ``GeometricMorphism.exists_pushforwardSpace_functor_eq_iff,
    ``GeometricMorphism.kanComplex_inverseImageSpace,
    ``GeometricMorphism.isWeaklyContractible_inverseImageSpace,
    ``GeometricMorphism.kanComplex_pushforwardSpace,
    ``GeometricMorphism.isWeaklyContractible_pushforwardSpace,
    ``GeometricMorphism.areHomotopic_pushforward_iff_inverseImage,
    ``exists_geometricMorphism_of_equivalence, ``exists_pushforward_eq_iff_of_areHomotopic,
    ``exists_inverseImage_eq_iff_of_areHomotopic]

universe u v

/-- The space of left adjoints is the fibre of the right endpoint projection over the vertex of
`g`. -/
example {C D : SSet.{u}} [C.Quasicategory] {g : D ⟶ C}
    (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    LeftAdjointSpace g hg = pullback (rightEndpoint C D) (rightAdjointPoint hg) := rfl

/-- Replacing the inverse image keeps the direct image definitionally. -/
example {X Y : SSet.{max (u + 1) v}} (φ : GeometricMorphism.{u, v} X Y) (f : Y ⟶ X)
    (hf : IsQuasicategoryLeftAdjoint f φ.pushforward) :
    (φ.replaceInverseImage f hf).pushforward = φ.pushforward := rfl
