module

import HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
Narrow-import and `@[expose]` unfolding regression test for
`HigherToposTheory.Chapter7.ProperGeometricMorphisms` (HTT Definition 7.3.1.4).
-/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``isLeftAdjointable_of_isEquivalence_vertical,
  ``quasicategory_of_isInfinityTopos,
  ``isQuasicategoryLeftAdjoint_id_of_isInfinityTopos,
  ``isLeftExact_id_of_isInfinityTopos,
  ``identityGeometricMorphism,
  ``identityGeometricMorphism_pushforward,
  ``identityGeometricMorphism_inverseImage,
  ``toSmallQuasicategory,
  ``vertexCarrier,
  ``vertexCarrier_quasicategory,
  ``coherentEdgeOfSimplex,
  ``edgeFunctor,
  ``IsGeometricMorphismEdge,
  ``rTop,
  ``isInfinityTopos_of_mem_rTop,
  ``isGeometricMorphismEdge_of_mem_rTop,
  ``innerFibration_rTop_ι,
  ``quasicategory_rTop,
  ``toposVertex,
  ``geometricMorphismEdge,
  ``geometricMorphismEdge_ι,
  ``edgeFunctor_geometricMorphismEdge,
  ``isIso_homMk_rTop_iff,
  ``squareUpperTriangle,
  ``squareLowerTriangle,
  ``squareDiag,
  ``squareCornerVertex,
  ``squareCorner,
  ``squareTopEdge,
  ``squareBottomEdge,
  ``squareLeftEdge,
  ``squareRightEdge,
  ``squareDiagEdge,
  ``squareTopEdge_src,
  ``squareTopEdge_tgt,
  ``squareBottomEdge_src,
  ``squareBottomEdge_tgt,
  ``squareLeftEdge_src,
  ``squareLeftEdge_tgt,
  ``squareRightEdge_src,
  ``squareRightEdge_tgt,
  ``squareDiagEdge_src,
  ``squareDiagEdge_tgt,
  ``squareTop,
  ``squareBottom,
  ``squareLeft,
  ``squareRight,
  ``squareDiagonal,
  ``toposSquareIso,
  ``IsLeftAdjointableToposSquare,
  ``isLeftAdjointableToposSquare_of_isEquivalence_vertical,
  ``isLeftAdjointableToposSquare_of_isEquivalence_horizontal,
  ``isPullbackSquare_of_isEquivalence_horizontal,
  ``exists_toposSquare_of_areHomotopic,
  ``IsCartesianRectangle,
  ``isCartesianRectangle_iff_right_and_outer,
  ``rectangleRightEdge,
  ``IsProperGeometricMorphism,
  ``isCategoricalEquivalence_squareLeft_of_isPullbackSquare,
  ``isProperGeometricMorphism_of_equivalence,
  ``isProperGeometricMorphism_id,
  ``isProperGeometricMorphism_of_isPullbackSquare,
  ``isProperGeometricMorphism_iff_of_areHomotopic]

-- Definitional unfolding checks for `@[expose]` public definitions under `module` isolation.
example (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    IsCartesianRectangle R =
      (IsPullbackSquare (leftSquareInclusion ≫ R) ∧ IsPullbackSquare (rightSquareInclusion ≫ R)) :=
  rfl

example (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    IsLeftAdjointableToposSquare σ = IsLeftAdjointableSquare (toposSquareIso σ) :=
  rfl

example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    IsProperGeometricMorphism p =
      (∀ (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
        IsCartesianRectangle R →
        rectangleRightEdge R = geometricMorphismEdge p →
        IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R)) :=
  rfl

example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (identityGeometricMorphism hX).pushforward = 𝟙 X :=
  rfl
