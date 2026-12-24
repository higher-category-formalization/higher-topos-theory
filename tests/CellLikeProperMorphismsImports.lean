module

import HigherToposTheory.Chapter7.CellLikeProperMorphisms

/-!
A `module` import of `HigherToposTheory.Chapter7.CellLikeProperMorphisms` gives base change for
proper geometric morphisms and both implications of HTT Corollary 7.3.6.5. They apply to a composite
of continuous maps.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeProperMorphisms HigherToposTheory.ProperGeometricMorphisms

universe u

example : List Lean.Name :=
  [``isLeftAdjointableToposSquare_of_isPullbackSquare,
    ``isIso_map_unit_app_iff_of_isPullbackSquare,
    ``isFullyFaithful_closedSubtoposInverseImage_iff,
    ``hasTrivialSheafShape_fibre_of_isProperGeometricMorphism,
    ``isFullyFaithful_sheafPullback_of_isProperGeometricMorphism,
    ``isToposCellLike_iff_hasFiberwiseTrivialShape]

/-- If `p` and `q` give cell-like morphisms and the points of `Z` are closed, then the fibres of the
composite `q ∘ p` have trivial shape. -/
example {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T1Space Z]
    {p : C(X, Y)} {q : C(Y, Z)}
    (hp : HasFullyFaithfulInverseImage (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)))
    (hq : HasFullyFaithfulInverseImage (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q)))
    (h : IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (q.comp p)))) :
    HasFiberwiseTrivialShape (q.comp p) := by
  refine hasFiberwiseTrivialShape_of_isToposCellLike ⟨h, ?_⟩
  refine (hasFullyFaithfulInverseImage_iff_of_areHomotopic
    (q := (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)).comp
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q))) ?_).2 (hp.comp hq)
  change AreHomotopic (sheafDirectImage ((uliftContinuousMap.{u, u + 1} q).comp
    (uliftContinuousMap.{u, u + 1} p)) spaces.{u}) (sheafDirectImage _ _ ≫ sheafDirectImage _ _)
  rw [sheafDirectImage_comp]
  exact AreHomotopic.refl _
