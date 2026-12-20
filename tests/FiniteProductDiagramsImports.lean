module

import HigherToposTheory.Chapter4.FiniteProductDiagrams

/-!
Import regression test for `HigherToposTheory.Chapter4.FiniteProductDiagrams`: the public
declarations resolve through the module, and the exposed predicates unfold by `Iff.rfl` in a
`module` consumer.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.trivialKanFibrations_restrict_inl_of_isFinal
  , ``HigherToposTheory.isIso_simplicialOvercategoryRestrict
  , ``HigherToposTheory.isIso_simplicialOvercategoryProjection_of_isInitial
  , ``HigherToposTheory.isLimitDiagram_iff_isFinal_of_isInitial
  , ``HigherToposTheory.emptyProductCone
  , ``HigherToposTheory.inl_emptyProductCone
  , ``HigherToposTheory.emptyProductCone_comp
  , ``HigherToposTheory.isFinal_iff_isProductDiagram_emptyProductCone
  , ``HigherToposTheory.PreservesFiniteProductDiagrams
  , ``HigherToposTheory.PreservesFiniteProductDiagrams.isFinal_image
  , ``HigherToposTheory.AdmitsFiniteProducts
  , ``HigherToposTheory.isLimitDiagram_of_fullSubcategory
  , ``HigherToposTheory.isLimitDiagram_comp_of_isLimitDiagram_comp
  , ``HigherToposTheory.IsStableUnderFiniteProductDiagrams
  , ``HigherToposTheory.isStableUnderFiniteProductDiagrams_of_admitsFiniteProducts
  , ``HigherToposTheory.preservesFiniteProductDiagrams_fullSubcategory_ι
  ]

-- The exposed defining predicates unfold definitionally in a `module` consumer.

example {C D : SSet.{u}} (f : C ⟶ D) :
    PreservesFiniteProductDiagrams f ↔
      ∀ (A : Type u) [Finite A]
        (g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C),
          IsProductDiagram g → IsProductDiagram (g ≫ f) :=
  Iff.rfl

example (C : SSet.{u}) :
    AdmitsFiniteProducts C ↔
      ∀ (A : Type u) [Finite A] (p : nerve (Discrete A) ⟶ C),
        ∃ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C,
          simplicialJoinInr _ _ ≫ g = p ∧ IsProductDiagram g :=
  Iff.rfl
