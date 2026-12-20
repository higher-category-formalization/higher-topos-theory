module

import HigherToposTheory.Chapter6.GroupoidObjects

/-!
Import regression test verifying that `HigherToposTheory.Chapter6.GroupoidObjects`
exports all expected public declarations with narrow imports, and that all exposed
defining predicates unfold by `Iff.rfl` in a modern `module` consumer. Run with
`lake env lean -DwarningAsError=true tests/GroupoidObjectsImports.lean` after building the Book.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.simplicialObjectAugmentationInclusion_eq
  , ``HigherToposTheory.AugmentedSimplicialObjectIn.forget_eq
  , ``HigherToposTheory.augmentedSimplicialObjectConeEquiv_apply
  , ``HigherToposTheory.IsGroupoidObject
  , ``HigherToposTheory.isGroupoidObject_iff_faceSquare
  , ``HigherToposTheory.isGroupoidObject_iff_weakEquivalence
  , ``HigherToposTheory.isGroupoidObject_iff_mono_weakEquivalence
  , ``HigherToposTheory.isGroupoidObject_iff_mono_trivialKan
  , ``HigherToposTheory.isGroupoidObject_iff_horn
  , ``HigherToposTheory.isGroupoidObject_iff_horn_trivialKan
  , ``HigherToposTheory.isGroupoidObject_iff_faceWedge
  , ``HigherToposTheory.isGroupoidObject_iff_faceWedge_trivialKan
  , ``HigherToposTheory.simplicialObjectVertexEquiv
  , ``HigherToposTheory.groupoidObjectProperty
  , ``HigherToposTheory.groupoidObjects
  , ``HigherToposTheory.mem_groupoidObjects_obj_zero_iff
  , ``HigherToposTheory.otherVertex
  , ``HigherToposTheory.otherVertex_ne
  , ``HigherToposTheory.compl_otherVertex_inter
  , ``HigherToposTheory.compl_otherVertex_union
  , ``HigherToposTheory.isGroupoidObject_iff_compl_edge_faceSquare
  , ``HigherToposTheory.augmentedSimplexDegree
  , ``HigherToposTheory.truncatedAugmentedSimplexProperty
  , ``HigherToposTheory.truncatedAugmentedSimplexIndex
  , ``HigherToposTheory.truncatedAugmentedSimplexInclusion
  , ``HigherToposTheory.augmentedSimplexVertex
  , ``HigherToposTheory.augmentedEmptyVertex
  , ``HigherToposTheory.IsPointwiseRightKan
  , ``HigherToposTheory.isPointwiseRightKan_iff
  , ``HigherToposTheory.isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension
  , ``HigherToposTheory.IsCechNerve
  , ``HigherToposTheory.isCechNerve_iff_isPointwiseRightKan
  , ``HigherToposTheory.augmentationPullbackSquareIndex
  , ``HigherToposTheory.augmentationCospanFunctor
  , ``HigherToposTheory.augmentationPullbackSquareIndex_inl
  , ``HigherToposTheory.augmentationPullbackSquareIndex_inr
  , ``HigherToposTheory.augmentationPullbackSquareIndex_edge_left
  , ``HigherToposTheory.augmentationPullbackSquareIndex_edge_right
  , ``HigherToposTheory.augmentationPullbackSquareIndex_edge_one
  , ``HigherToposTheory.augmentationPullbackSquare
  , ``HigherToposTheory.range_augmentationPullbackSquareIndex_le
  , ``HigherToposTheory.isCechNerve_iff
  , ``HigherToposTheory.geometricRealizationVertexEquiv
  , ``HigherToposTheory.geometricRealizationVertexEquiv_apply
  , ``HigherToposTheory.geometricRealizationVertexEquiv_symm_apply
  , ``HigherToposTheory.isGeometricRealization_iff_isInfinityColimit
  , ``HigherToposTheory.exists_isGeometricRealization_iff_exists_isInfinityColimit
  , ``HigherToposTheory.geometricRealizations
  , ``HigherToposTheory.geometricRealizations_eq_bot_iff
  , ``HigherToposTheory.geometricRealizations_contractibleKan
  , ``HigherToposTheory.geometricRealizations_eq_bot_or_contractibleKan
  , ``HigherToposTheory.IsEffectiveGroupoid
  , ``HigherToposTheory.isEffectiveGroupoid_iff
  , ``HigherToposTheory.IsEffectiveGroupoid.isGroupoidObject
  , ``HigherToposTheory.isCechNerve_const
  , ``HigherToposTheory.isGroupoidObject_const
  , ``HigherToposTheory.isEffectiveGroupoid_const
  ]

-- Verify all exposed defining predicates unfold definitionally (`Iff.rfl`) in a modern `module`.

example {C : SSet.{u}} (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)),
        S ∪ T = Finset.univ → ∀ h : S ∩ T = {s},
          IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U S T s h) :=
  Iff.rfl

example {B C : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) (f : B ⟶ C) :
    IsPointwiseRightKan P f ↔
      ∀ x : B _⦋0⦌, IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone P f x) :=
  Iff.rfl

example {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    IsCechNerve V ↔
      IsPointwiseRightKan (truncatedAugmentedSimplexProperty 0) V :=
  Iff.rfl

example {C : SSet.{u}} (U : SimplicialObjectIn C) :
    IsEffectiveGroupoid U ↔
      ∃ V : AugmentedSimplicialObjectIn C, IsGeometricRealization U V ∧ IsCechNerve V :=
  Iff.rfl

example {C : SSet.{u}} (U : SimplicialObjectIn C) (c : (simplicialUndercategory U) _⦋0⦌) :
    ((geometricRealizationVertexEquiv U).symm c).val =
      (augmentedSimplicialObjectConeEquiv C).symm (simplicialUndercategoryVertexEquiv U c).val :=
  rfl
