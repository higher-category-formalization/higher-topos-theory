import HigherToposTheory

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoveringsImports

/-- Public root export inventory for HTT §6.5.3 (`6.5.3.2`, `6.5.3.3`). -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.coskeletonPrevDegree
  , ``HigherToposTheory.coskeletonPrevDegree_zero
  , ``HigherToposTheory.coskeletonPrevDegree_succ
  , ``HigherToposTheory.simplexVertex
  , ``HigherToposTheory.exists_eq_simplexVertex
  , ``HigherToposTheory.evalAtDegree
  , ``HigherToposTheory.evalAtDegree_app_functionSpaceVertexEquiv
  , ``HigherToposTheory.simplexFaceEdge
  , ``HigherToposTheory.SimplicialObjectIn.faceMap
  , ``HigherToposTheory.SimplicialObjectIn.faceMap_edge
  , ``HigherToposTheory.SimplicialObjectIn.face₀
  , ``HigherToposTheory.SimplicialObjectIn.face₁
  , ``HigherToposTheory.SimplicialObjectIn.edgeAtDegree
  , ``HigherToposTheory.isEffectiveEpimorphism_edgeAtDegree_iff
  , ``HigherToposTheory.edgeAtDegree_naturality_homMk
  , ``HigherToposTheory.bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan
  , ``HigherToposTheory.IsCoskeletonUnit
  , ``HigherToposTheory.IsCoskeletonUnit.exists_iso_comp
  , ``HigherToposTheory.IsCoskeletonUnit.areHomotopic_degree
  , ``HigherToposTheory.IsCoskeletonUnit.isEffectiveEpimorphism_degree_iff
  , ``HigherToposTheory.isCoskeletonUnit_adjunctionUnit
  , ``HigherToposTheory.IsHypercovering
  , ``HigherToposTheory.IsEffectiveHypercovering
  , ``HigherToposTheory.IsEffectiveHypercovering.isHypercovering
  , ``HigherToposTheory.isHypercovering_iff_of_units
  , ``HigherToposTheory.isHypercovering_iff_forall_rightExtension
  , ``HigherToposTheory.IsInfinityTopos.admitsCountableLimits
  , ``HigherToposTheory.IsEffectiveHypercovering.isFinal_of_isGeometricRealization
  , ``HigherToposTheory.isEffectiveHypercovering_iff_of_isGeometricRealization
  , ``HigherToposTheory.isPointwiseRightKan_bot_iff
  , ``HigherToposTheory.isCoskeletonUnit_bot_iff
  , ``HigherToposTheory.isFinal_of_isCoskeletonUnit_bot
  , ``HigherToposTheory.isFinal_coskeleton_bot_degree_zero
  , ``HigherToposTheory.isHypercovering_degree_zero_iff
  , ``HigherToposTheory.IsHypercovering.isEffectiveEpimorphism_to_isFinal
  , ``HigherToposTheory.zeroProductConeIndex
  , ``HigherToposTheory.simplicialProductCone
  , ``HigherToposTheory.isPointwiseRightKan_zero_iff
  , ``HigherToposTheory.limitConeApex_simplicialProductCone
  , ``HigherToposTheory.simplicialProductCone_base_vertex
  , ``HigherToposTheory.limitConeLeg_simplicialProductCone_edge
  , ``HigherToposTheory.isProductDiagram_and_isIso_degree_zero_of_isCoskeletonUnit_zero
  , ``HigherToposTheory.areHomotopic_coskeletonUnit_zero_degree_one
  , ``HigherToposTheory.IsHypercovering.isEffectiveEpimorphism_to_binaryProduct
  , ``HigherToposTheory.isHypercovering_degree_one_iff
  , ``HigherToposTheory.IsPointwiseRightKan.precomp_of_range_eq_fullSubcategory
  , ``HigherToposTheory.isPointwiseRightKan_iff_of_middleExtension
  , ``HigherToposTheory.IsPointwiseRightKan.of_le
  , ``HigherToposTheory.isPointwiseRightKan_zero_of_isCechNerve_isFinal
  , ``HigherToposTheory.isHypercovering_of_isCechNerveOf_isFinal
  , ``HigherToposTheory.isEffectiveHypercovering_of_isCechNerveOf_isFinal
  , ``HigherToposTheory.isEffectiveHypercovering_const_of_isFinal ]

/-! ### `@[expose]` definitional unfolding checks from the root import -/

example (n : ℕ) :
    coskeletonPrevDegree n =
      match n with
      | 0 => ⊥
      | k + 1 => (k : WithBot ℕ) :=
  rfl

example {X : SSet.{0}} (k : WithBot ℕ) {u v : (simplicialObjectCategory X) _⦋0⦌}
    (α : Edge u v) :
    IsCoskeletonUnit k α ↔
      IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{0} k)
        ((functionSpaceVertexEquiv (simplexCategoryNerve.{0}).op X).symm v) ∧
      IsIso (homMk (α.map (SimplicialCoskeleton.restriction k X))) :=
  Iff.rfl

example {X : SSet.{0}} (U : SimplicialObjectIn X) :
    IsHypercovering U ↔
      ∀ n : ℕ,
        ∃ (v : (simplicialObjectCategory X) _⦋0⦌)
          (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{0}).op X U) v),
          IsCoskeletonUnit (coskeletonPrevDegree n) α ∧
            IsEffectiveEpimorphism (α.map (evalAtDegree X n)) :=
  Iff.rfl

example {X : SSet.{0}} (U : SimplicialObjectIn X) :
    IsEffectiveHypercovering U ↔
      IsHypercovering U ∧
        ∃ V : AugmentedSimplicialObjectIn X,
          IsGeometricRealization U V ∧ IsFinal X (V.app (op ⦋0⦌) augmentedEmptyVertex) :=
  Iff.rfl

/-! ### Arbitrary ambient universe `IsInfinityTopos.{u, v}` regression checks -/

section AmbientUniverses

universe u v

/-- Root-import regression starting from `hX : IsInfinityTopos.{u, v} X` alone at independent
site universe `u` and ambient universe `v`. -/
example {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    SimplicialCoskeleton.AdmitsCountableLimits X :=
  hX.admitsCountableLimits

/-- Root-import regression applying `isHypercovering_iff_forall_rightExtension` directly from
`hX : IsInfinityTopos.{u, v} X` alone at independent universes `u` and `v`. -/
example {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) (U : SimplicialObjectIn X) :
    let : X.Quasicategory := hX.quasicategory
    IsHypercovering U ↔
      ∀ (n : ℕ) (R : SimplicialCoskeleton.RightExtension (coskeletonPrevDegree n) X)
        (η : AdjunctionUnitTransformation
          (SimplicialCoskeleton.restriction (coskeletonPrevDegree n) X) R.extension),
        η.IsUnit →
          IsEffectiveEpimorphism
            ((η.component (functionSpaceVertexEquiv (simplexCategoryNerve.{max (u + 1) v}).op X U)).map
              (evalAtDegree X n)) :=
  let : X.Quasicategory := hX.quasicategory
  isHypercovering_iff_forall_rightExtension hX.admitsCountableLimits U

/-- Downstream compatibility check at the specialized ambient universe `v = u + 1`
(matching callers such as `hX : IsInfinityTopos.{u, u + 1} X`). -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (U : SimplicialObjectIn X) :
    IsHypercovering U ↔
      ∀ (n : ℕ) (R : SimplicialCoskeleton.RightExtension (coskeletonPrevDegree n) X)
        (η : AdjunctionUnitTransformation
          (SimplicialCoskeleton.restriction (coskeletonPrevDegree n) X) R.extension),
        η.IsUnit →
          IsEffectiveEpimorphism
            ((η.component (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 1}).op X U)).map
              (evalAtDegree X n)) :=
  isHypercovering_iff_forall_rightExtension hX.admitsCountableLimits U

end AmbientUniverses

end HigherToposTheory.HypercoveringsImports
