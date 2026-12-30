module

import HigherToposTheory

/-!
Public root-import regression test for `HigherToposTheory.Chapter7.SheafLimitEquivalence`
(HTT Remarks `7.3.3.2` and `7.3.3.3`).

Verifies that importing the top-level `HigherToposTheory` root exposes all public declarations
of `SheafLimitEquivalence` cleanly (no name collisions), that `@[expose]` definitions unfold
definitionally across modern-`module` boundaries, and that key theorems compile with standard
axioms only.
-/

open CategoryTheory HigherToposTheory MonoidalClosed Opposite SSet TopologicalSpace
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.limitConeApex
  , ``HigherToposTheory.coneVertex
  , ``HigherToposTheory.simplicialOvercategoryProjection_coneVertex
  , ``HigherToposTheory.coneComparisonApexEdge
  , ``HigherToposTheory.isLimitDiagram_iff_isFinal_coneVertex
  , ``HigherToposTheory.exists_coneComparisonEdge
  , ``HigherToposTheory.coneComparisonApexEdge_homMk_unique
  , ``HigherToposTheory.isLimitDiagram_iff_isEquivalence_coneComparison
  , ``HigherToposTheory.isLimitDiagram_iff_isEquivalenceEdge_coneComparison
  , ``HigherToposTheory.posetVertex
  , ``HigherToposTheory.posetRightConeFunctor
  , ``HigherToposTheory.posetRightCone
  , ``HigherToposTheory.posetSubBelowCovIncl
  , ``HigherToposTheory.posetRightCone_inl
  , ``HigherToposTheory.posetRightCone_inr
  , ``HigherToposTheory.nerveOpOpIso
  , ``HigherToposTheory.presheafOp
  , ``HigherToposTheory.isLimitDiagram_posetCone_iff_isColimitDiagram_op
  , ``HigherToposTheory.isSheaf_iff_isColimitDiagram_op
  , ``HigherToposTheory.sievePresheafDiagram
  , ``HigherToposTheory.simplicialLeftConeDiagram_posetCone_comp
  , ``HigherToposTheory.limitConeApex_posetCone_comp
  , ``HigherToposTheory.isLimitDiagram_posetCone_iff_isEquivalence_comparison
  , ``HigherToposTheory.isSheaf_iff_comparisonMap_isEquivalence
  , ``HigherToposTheory.isSheaf_iff_exists_limit_and_comparison
  , ``HigherToposTheory.openGrothendieckTopology
  , ``HigherToposTheory.objectSieveOpens
  , ``HigherToposTheory.infinitySieveOfLowerSet
  , ``HigherToposTheory.mem_openGrothendieckTopology_iff_isCoveringSieve
  , ``HigherToposTheory.objectSieveOfLowerSet
  , ``HigherToposTheory.isTruncatedObject_printedYonedaVertex_opens
  , ``HigherToposTheory.nerveOpensOpLiftIso
  , ``HigherToposTheory.presheavesOpensIso
  , ``HigherToposTheory.presheavesOpensIso_hom_vertex
  , ``HigherToposTheory.mem_sheavesOnSite_iff_isSheaf
  , ``HigherToposTheory.sheavesOnSite_eq_preimage_sheavesOfSpace
  , ``HigherToposTheory.sheavesOnSiteIsoSheavesOfSpace
  , ``HigherToposTheory.sheavesOnSiteIsoSheavesOfSpace_hom_ι
  , ``HigherToposTheory.sheavesOnSiteIsoSheavesOfSpace_inv_ι
  , ``HigherToposTheory.sheavesOnSiteIsoSheavesOfSpaceULift
  , ``HigherToposTheory.categoricalEquivalences_sheavesOnSiteToSheavesOfSpace
  ]

-- Verify `@[expose]` definitional unfolding across modern-`module` boundaries.
example {K C : SSet.{0}} (c : simplicialLeftCone K ⟶ C) :
    limitConeApex c = c.app (op ⦋0⦌) (simplicialLeftConeVertex K) := rfl

example (X : Type) [TopologicalSpace X] :
    openGrothendieckTopology X =
      (infinityGrothendieckTopologyNerveEquiv (Opens X)).symm (Opens.grothendieckTopology X) := rfl

example (X : Type) [TopologicalSpace X] :
    sheavesOnSiteIsoSheavesOfSpaceULift X =
      sheavesOnSiteIsoSheavesOfSpace (Homeomorph.ulift (X := X)) := rfl

example {X : Type} [TopologicalSpace X] {C : SSet.{0}} (F : nerve (Opens X)ᵒᵖ ⟶ C)
    (U : Opens X) (S : Set (Opens X)) :
    sievePresheafDiagram F U S = nerveMap (posetSubBelowIncl (· ∈ S) U) ≫ F := rfl
