module

import HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
Import regression test verifying that `HigherToposTheory.Chapter5.TruncatedMorphisms`
exports all expected public declarations with narrow imports, including definitional
exposure of the HTT 5.5.6.8 predicates `IsTruncatedKanMap` and `IsTruncatedMorphism`.
Run with `lake env lean -DwarningAsError=true tests/TruncatedMorphismsImports.lean`
after building the Book.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

example {X Y : SSet.{u}} (k : ℤ) (f : X ⟶ Y) :
    IsTruncatedKanMap k f ↔
      ∀ (R : KanFibrationReplacement f) (y : Y _⦋0⦌),
        IsHomotopyTruncated k (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) :=
  Iff.rfl

example {C : SSet.{u}} [C.Quasicategory] (k : ℤ) {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    IsTruncatedMorphism k f ↔ ∀ x : C _⦋0⦌, IsTruncatedKanMap k (edgePostcompose x f) :=
  Iff.rfl

example : List Lean.Name :=
  [ ``HigherToposTheory.IsTruncatedKanMap
  , ``HigherToposTheory.isTruncatedKanMap_iff
  , ``HigherToposTheory.IsTruncatedKanMap.mono
  , ``HigherToposTheory.isTruncatedKanMap_iff_exists
  , ``HigherToposTheory.isTruncatedKanMap_iff_of_fibration
  , ``HigherToposTheory.isTruncatedKanMap_iff_of_homotopySquare
  , ``HigherToposTheory.isTruncatedKanMap_iff_of_homotopy
  , ``HigherToposTheory.isTruncatedKanMap_neg_two_iff
  , ``HigherToposTheory.isHomotopyTruncated_source_iff_isTruncatedKanMap
  , ``HigherToposTheory.isHomotopyTruncated_ulift_iff
  , ``HigherToposTheory.isTruncatedKanMap_ulift_iff
  , ``HigherToposTheory.isTruncatedKanMap_ihom
  , ``HigherToposTheory.isHomotopyTruncated_ihom
  , ``HigherToposTheory.isTruncatedObject_spaces_iff
  , ``HigherToposTheory.edgePostcompose
  , ``HigherToposTheory.IsTruncatedMorphism
  , ``HigherToposTheory.isTruncatedMorphism_iff
  , ``HigherToposTheory.IsTruncatedMorphism.mono
  , ``HigherToposTheory.edgePostcomposeReplacement
  , ``HigherToposTheory.sharedOvercategoryVertex
  , ``HigherToposTheory.overcategoryVertex
  , ``HigherToposTheory.isTruncatedMorphism_iff_isTruncatedObject_overcategory
  , ``HigherToposTheory.IsRightFibration.isTruncatedMorphism_map_iff
  , ``HigherToposTheory.isTruncatedObject_source_iff_isTruncatedMorphism
  , ``HigherToposTheory.isTruncatedMorphism_neg_two_iff_isIso
  , ``HigherToposTheory.IsMonomorphism
  , ``HigherToposTheory.overcategoryEdgeToTarget
  , ``HigherToposTheory.isMonomorphism_iff_isFullyFaithful_overcategoryEdgeToTarget
  , ``HigherToposTheory.IsBifibration.isCocartesianFibration_fst
  , ``HigherToposTheory.isCocartesianFibration_arrowEndpoint_one
  , ``HigherToposTheory.arrowVertexEdge
  , ``HigherToposTheory.arrowTargetFiberIsoFatOvercategory
  , ``HigherToposTheory.IsLimitDiagram.isTruncatedMorphism_of_pullback
  , ``HigherToposTheory.spacesEdge
  , ``HigherToposTheory.isTruncatedMorphism_spacesEdge_iff
  , ``HigherToposTheory.isHomotopyTruncated_iff_forall_isTruncatedObject
  , ``HigherToposTheory.cospanDiag
  , ``HigherToposTheory.horn₂₂_ι₀₂_comp_cospanDiag
  , ``HigherToposTheory.horn₂₂_ι₁₂_comp_cospanDiag
  , ``HigherToposTheory.selfPullbackCone
  , ``HigherToposTheory.simplicialJoinInr_selfPullbackCone
  , ``HigherToposTheory.selfPullbackVertex
  , ``HigherToposTheory.selfPullbackVertex_projection
  , ``HigherToposTheory.isTruncatedMorphism_iff_diagonal
  , ``HigherToposTheory.IsLeftExact.isLimitDiagram_postcomp
  , ``HigherToposTheory.IsLeftExact.isFinal_image
  , ``HigherToposTheory.IsLeftExact.isTruncatedMorphism_map
  , ``HigherToposTheory.IsLeftExact.isTruncatedObject_map
  ]
