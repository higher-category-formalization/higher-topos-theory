module

import HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import all Examples.CompactArrowPointComma

/-! The comparison square over the identity of the walking edge retains the actual
empty-to-point arrow when the coefficient category changes to spaces. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.InternalLeftFibration
open HigherToposTheory.Examples.CompactArrowPointComma (Y U V baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

example :
    let K := (Δ[1] : SSet.{1})
    let I := SSet.functionSpaceVertexEquiv K K (𝟙 K)
    let a := overcategoryVertex (Edge.id I)
    let b := (pointSliceMap ((ihom K).map baseChange) I).app (op ⦋0⦌) a
    comparisonSquare (imageDiagram baseChange I) b (𝟙 K) = fst K K ≫ baseChange ∧
      IsPullbackSquare (comparisonSquare (imageDiagram baseChange I) b (𝟙 K)) ∧
      edgeEndpointPoint baseChange 0 ≠ edgeEndpointPoint baseChange 1 := by
  intro K I a b
  have h : comparisonSquare (imageDiagram baseChange I) b (𝟙 K) = fst K K ≫ baseChange := by
    rw [comparisonSquare_pointSliceMap, comparisonSquare_identity]
    change (fst K K ≫ 𝟙 K ≫ (SSet.functionSpaceVertexEquiv K K).symm
      (SSet.functionSpaceVertexEquiv K K (𝟙 K))) ≫ baseChange = fst K K ≫ baseChange
    rw [Equiv.symm_apply_apply, Category.id_comp, Category.comp_id]
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    apply isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint
    · rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
  · rw [HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_zero,
      HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_one]
    intro e
    have hVU : V = U := by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv e
    have hT := congrArg (fun x : Y _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hVU
    change PEmpty = Fin 1 at hT
    exact (cast hT.symm (0 : Fin 1)).elim

example :
    let K := (Δ[1] : SSet.{1})
    let I := SSet.functionSpaceVertexEquiv K Y baseChange
    let hR : HigherToposTheory.IsLeftExact (FilteredDiagonalBaseChange.diagonalFunctor K Y) :=
      FilteredDiagonalBaseChange.isLeftExact_diagonalFunctor K Y admitsFiniteColimits_op_spaces
    HigherToposTheory.IsLeftExact (map hR (fun _ : Unit ↦ 𝟙 K) I) := by
  intro K I hR
  exact isLeftExact_map admitsFiniteColimits_op_spaces hR (fun _ : Unit ↦ 𝟙 K) I
