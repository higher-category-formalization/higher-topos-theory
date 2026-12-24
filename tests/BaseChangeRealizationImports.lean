module

import HigherToposTheory.Chapter7.BaseChangeRealization

/-!
Import and public-exposure check for `HigherToposTheory.Chapter7.BaseChangeRealization`.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory.BaseChangeRealization

namespace HigherToposTheory.Tests

def baseChangeRealizationExports : List Lean.Name :=
  [ ``HigherToposTheory.BaseChangeRealization.simplicialGeometricWeakEquivalences_of_cylinder_lifting,
    ``HigherToposTheory.BaseChangeRealization.orderedSimplexVertices,
    ``HigherToposTheory.BaseChangeRealization.cellularPresheafOfSupport,
    ``HigherToposTheory.BaseChangeRealization.cellularPresheafOfSupport_ι,
    ``HigherToposTheory.BaseChangeRealization.mono_cellularPresheafOfSupport_ι,
    ``HigherToposTheory.BaseChangeRealization.cellularPresheafOfSupport_hasSupport,
    ``HigherToposTheory.BaseChangeRealization.cellVertices,
    ``HigherToposTheory.BaseChangeRealization.relWeights,
    ``HigherToposTheory.BaseChangeRealization.relWeights_ι,
    ``HigherToposTheory.BaseChangeRealization.continuous_relWeight,
    ``HigherToposTheory.BaseChangeRealization.relSpace_ext,
    ``HigherToposTheory.BaseChangeRealization.base_mem_support_of_pos_weights,
    ``HigherToposTheory.BaseChangeRealization.exists_locallyFinite_straightHomotopy,
    ``HigherToposTheory.BaseChangeRealization.exists_continuous_of_locallyFiniteSupport,
    ``HigherToposTheory.BaseChangeRealization.simplexTimeMap,
    ``HigherToposTheory.BaseChangeRealization.cylOfHomotopy,
    ``HigherToposTheory.BaseChangeRealization.LocallyFiniteSupportCondition,
    ``HigherToposTheory.BaseChangeRealization.locallyFiniteSliceMappingSpace,
    ``HigherToposTheory.BaseChangeRealization.mem_locallyFiniteSliceMappingSpace_iff,
    ``HigherToposTheory.BaseChangeRealization.cellularPresheafOfSupport_orderedSupportData,
    ``HigherToposTheory.BaseChangeRealization.relWeights_orderedSupportData,
    ``HigherToposTheory.BaseChangeRealization.locallyFiniteSliceMappingSpace_orderedSupportData,
    ``HigherToposTheory.BaseChangeRealization.not_kanComplex_locallyFiniteSliceMappingSpace,
    ``HigherToposTheory.BaseChangeRealization.piecewiseTime,
    ``HigherToposTheory.BaseChangeRealization.piecewiseTime_zero,
    ``HigherToposTheory.BaseChangeRealization.piecewiseTime_one,
    ``HigherToposTheory.BaseChangeRealization.simplicialGeometricWeakEquivalences_of_straightLineClosed,
    ``HigherToposTheory.BaseChangeRealization.openFσPreimage,
    ``HigherToposTheory.BaseChangeRealization.openFσPreimageOp,
    ``HigherToposTheory.BaseChangeRealization.pushforwardPresheaf,
    ``HigherToposTheory.BaseChangeRealization.pullbackPresheaf,
    ``HigherToposTheory.BaseChangeRealization.pullbackPresheafAdjunction,
    ``HigherToposTheory.BaseChangeRealization.pullbackPresheaf_isQuillenAdjunction,
    ``HigherToposTheory.BaseChangeRealization.pullbackOverSpace,
    ``HigherToposTheory.BaseChangeRealization.pullbackOverObj,
    ``HigherToposTheory.BaseChangeRealization.pullbackOverMap,
    ``HigherToposTheory.BaseChangeRealization.pullbackOver,
    ``HigherToposTheory.BaseChangeRealization.pullbackOverFst,
    ``HigherToposTheory.BaseChangeRealization.pullbackOverSnd,
    ``HigherToposTheory.BaseChangeRealization.relativeSingularPullbackOverIso,
    ``HigherToposTheory.BaseChangeRealization.singPullbackNatTrans,
    ``HigherToposTheory.BaseChangeRealization.baseChangeComparison,
    ``HigherToposTheory.BaseChangeRealization.baseChangeComparison_homEquiv,
    ``HigherToposTheory.BaseChangeRealization.baseChangeComparison_naturality,
    ``HigherToposTheory.BaseChangeRealization.baseChangeComparison_ι_lanUnit,
    ``HigherToposTheory.BaseChangeRealization.lanCellularIso,
    ``HigherToposTheory.BaseChangeRealization.isWeakEquivalence_baseChangeComparison_cellular,
    ``HigherToposTheory.BaseChangeRealization.weakEquivalence_pullbackOver_map_of_cofibrant,
    ``HigherToposTheory.BaseChangeRealization.isWeakEquivalence_baseChangeComparison_iff_of_weakEquivalence,
    ``HigherToposTheory.BaseChangeRealization.isWeakEquivalence_baseChangeComparison ]

-- Verify modern-`module` `@[expose]` definitional unfolding:

example {X Y : TopCat.{0}} (p : X ⟶ Y) (Z : Over Y) :
    pullbackOverSpace p Z = { q : Z.left × X // Z.hom q.1 = p q.2 } :=
  rfl

example {X Y : TopCat.{0}} (p : X ⟶ Y) :
    pushforwardPresheaf p = (Functor.whiskeringLeft _ _ _).obj (openFσPreimageOp p) :=
  rfl

example {X Y : TopCat.{0}} (p : X ⟶ Y) :
    pullbackPresheaf p = (openFσPreimageOp p).lan :=
  rfl

example {Y : TopCat.{0}} {B : Set (Opens Y)} {V : Type 0} [LinearOrder V]
    (U : Finset V → B) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (p : Over Y) {n : SimplexCategory}
    (τ : SliceMappingSimplex p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) n) :
    τ ∈ (locallyFiniteSliceMappingSpace U hAnti p).obj (op n) ↔
      LocallyFiniteSupportCondition U hAnti p τ :=
  Iff.rfl

example {Y : TopCat.{0}} {B : Set (Opens Y)} {V : Type 0} [LinearOrder V]
    (U : Finset V → B) (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀)
    (p : Over Y) {n : SimplexCategory}
    (τ : SliceMappingSimplex p (RelativeRealization.obj (cellularPresheafOfSupport U hAnti)) n) :
    LocallyFiniteSupportCondition U hAnti p τ ↔
      ∃ O : V → Set (p.left × Convexity.StdSimplex ℝ (Fin (n.len + 1))),
        (∀ v, IsOpen (O v)) ∧
        LocallyFinite O ∧
        (∀ v, tsupport (fun z ↦ (relWeights (cellularPresheafOfSupport_ι U hAnti) (τ.1 z)).weights v) ⊆ O v) ∧
        (∀ V₀ : Finset V, (⋂ v ∈ V₀, O v) ⊆
          (fun z : p.left × Convexity.StdSimplex ℝ (Fin (n.len + 1)) ↦ p.hom z.1) ⁻¹' (U V₀).1) :=
  Iff.rfl

end HigherToposTheory.Tests
