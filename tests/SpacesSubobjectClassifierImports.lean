module

import HigherToposTheory.Chapter6.SpacesSubobjectClassifier

/-!
Import regression test for `HigherToposTheory.Chapter6.SpacesSubobjectClassifier` (toward HTT
Example 6.1.6.2). This file is itself a module, so it sees only what the module exports. The
union of components cut out by a label is exposed with its defining membership, its Kan
complex and fibration instances are found by instance search, and the reduction of the example
to the finality of the inclusion of `true` elaborates for `spaces.{u}` in `SSet.{u + 1}`.
-/

open CategoryTheory HomotopicalAlgebra Limits SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace SpacesSubobjectClassifierImportTests

example {Y : SSet.{u}} {A : Type u} (χ : Y ⟶ (discreteKan A).obj) (a : A)
    {n : SimplexCategoryᵒᵖ} (σ : Y.obj n) :
    σ ∈ (discreteFiber χ a).obj n ↔ χ.app n σ = a :=
  Iff.rfl

example {Y : SSet.{u}} [Y.KanComplex] {A : Type u} (χ : Y ⟶ (discreteKan A).obj) (a : A) :
    (discreteFiber χ a : SSet.{u}).KanComplex ∧ Fibration (discreteFiber χ a).ι ∧
      Fibration (discreteKanPoint a) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The finality step of HTT Example 6.1.6.2, as a statement. It is proved in
`SpacesSubobjectClassifierFinality`. -/
example : Prop :=
  SimplicialMap.IsHFinal spacesTrueVertex.{u}

example : List Lean.Name :=
  [ ``HigherToposTheory.discreteFiber
  , ``HigherToposTheory.mem_discreteFiber_iff
  , ``HigherToposTheory.mem_discreteFiber_iff_of_edge
  , ``HigherToposTheory.mem_discreteFiber_iff_vertex
  , ``HigherToposTheory.discreteLabelComponents
  , ``HigherToposTheory.discreteFiber_eq_componentSubcomplex
  , ``HigherToposTheory.discreteKanPoint
  , ``HigherToposTheory.discreteFiberToPoint
  , ``HigherToposTheory.isPullback_discreteFiber
  , ``HigherToposTheory.fibration_discreteKanPoint
  , ``HigherToposTheory.fibration_discreteFiber_ι
  , ``HigherToposTheory.kanComplex_discreteFiber
  , ``HigherToposTheory.isPullbackSquare_discreteFiber
  , ``HigherToposTheory.isTruncatedKanMap_discreteFiber_ι
  , ``HigherToposTheory.isTruncatedKanMap_neg_one_iff_exists_discreteFiber
  , ``HigherToposTheory.isMonomorphism_spacesEdge_iff_exists_discreteFiber
  , ``HigherToposTheory.isMonomorphism_spacesEdge_discreteFiber_ι
  , ``HigherToposTheory.isMonomorphism_spacesEdge_discreteKanPoint
  , ``HigherToposTheory.spacesTrueArrow
  , ``HigherToposTheory.spacesTrueArrow_mem_monomorphismArrows
  , ``HigherToposTheory.spacesTrueVertex
  , ``HigherToposTheory.spacesTrueArrow_target
  , ``HigherToposTheory.isSubobjectClassifier_of_isHFinal
  , ``HigherToposTheory.hasSimplicialHomotopyInverse_iff_bijective_mapπ₀
  , ``HigherToposTheory.isDiscreteObject_spaces_discreteKan
  , ``HigherToposTheory.exists_isInfinityLimit_spaces
  , ``HigherToposTheory.exists_isInfinityLimit_spaces_horn22
  , ``HigherToposTheory.rightFibrations_spacesMonoTarget
  , ``HigherToposTheory.spacesTrueVertex_target
  , ``HigherToposTheory.isHFinal_spacesTrueVertex_iff
  , ``HigherToposTheory.spacesTrueArrow_eq_discreteSpaces
  , ``HigherToposTheory.isMonomorphism_spaces_iff_exists_discreteFiber
  , ``HigherToposTheory.discreteFiberSquare_rightEdge
  , ``HigherToposTheory.discreteFiberSquare_leftEdge ]

end SpacesSubobjectClassifierImportTests
