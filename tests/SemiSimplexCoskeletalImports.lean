module

import HigherToposTheory.Chapter6.SemiSimplexCoskeletal

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.SemiSimplexCoskeletal
open scoped Simplicial

universe u

example {X : SSet.{u}} [X.Quasicategory] (n : ℕ) (U : SimplexIndex.{u} ⟶ X) :
    IsCoskeletal n U ↔ IsSemiCoskeletal n (semiSimplexInclusion ≫ U) :=
  isCoskeletal_iff_isSemiCoskeletal n U

example {X : SSet.{u}} [X.Quasicategory] (n : ℕ) (U : SimplexIndex.{u} ⟶ X)
    (h : ∀ m : SimplexCategory,
      IsLimitDiagram (simplicialRightCommaCone (SimplexCategory.Truncated.inclusion n) m ≫ U)) :
    ∀ m : SemiSimplexCategory,
      IsLimitDiagram (simplicialRightCommaCone (semiTruncatedInclusion n) m ≫ (semiSimplexInclusion ≫ U)) :=
  (isCoskeletal_iff_isSemiCoskeletal n U).1 h
