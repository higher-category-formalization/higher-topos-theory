module

import HigherToposTheory.Chapter7.GroupObjects

/-!
Import regression test for `HigherToposTheory.Chapter7.GroupObjects`: the public declarations
resolve through the module, and the exposed predicates unfold by `Iff.rfl` in a `module`
consumer.
-/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.IsGroupObject
  , ``HigherToposTheory.IsPointedObject
  , ``HigherToposTheory.groupObjectProperty
  , ``HigherToposTheory.groupObjects
  , ``HigherToposTheory.mem_groupObjects_obj_zero_iff
  , ``HigherToposTheory.groupObjects_le_groupoidObjects
  , ``HigherToposTheory.FacePairIndex
  , ``HigherToposTheory.facePairInclusion
  , ``HigherToposTheory.faceCospanApex
  , ``HigherToposTheory.yonedaEquiv_faceCospanApex
  , ``HigherToposTheory.faceProductRestriction
  , ``HigherToposTheory.isLimitDiagram_faceCospan_iff_isProductDiagram
  , ``HigherToposTheory.faceProductDiagram
  , ``HigherToposTheory.faceCospanApex_faceSquareDiagram
  , ``HigherToposTheory.isGroupObject_iff_isProductDiagram
  , ``HigherToposTheory.faceProductDiagram_comp
  , ``HigherToposTheory.IsGroupObject.comp_of_preservesFiniteProductDiagrams
  , ``HigherToposTheory.simplicialObjectVertexEquiv_ihom_map
  , ``HigherToposTheory.range_groupObjects_ihom_map_le
  , ``HigherToposTheory.isGroupObject_fullSubcategory_iff
  , ``HigherToposTheory.isGroupObject_fullSubcategory_iff_of_admitsFiniteProducts
  ]

-- The exposed defining predicates unfold definitionally in a `module` consumer.

example {C : SSet.{u}} (U : SimplicialObjectIn C) :
    IsGroupObject U ↔ IsGroupoidObject U ∧ IsFinal C (SSet.yonedaEquiv (U.degree 0)) :=
  Iff.rfl

example {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPointedObject f ↔ IsFinal C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) :=
  Iff.rfl
