module

import HigherToposTheory

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``HigherToposTheory.isCartesianEdge_compactCommaCounitTransport,
  ``HigherToposTheory.compactCommaArrowToFixedTargetSlice,
  ``HigherToposTheory.compactCommaArrowToFixedTargetSlice_ι,
  ``HigherToposTheory.compactCommaArrowToFixedTargetSlice_endpoint,
  ``HigherToposTheory.exists_cartesianTargetCounitSection,
  ``HigherToposTheory.arrowSquare_target_faces,
  ``HigherToposTheory.arrowVertexInSliceOfEq,
  ``HigherToposTheory.sliceProj_arrowVertexInSliceOfEq,
  ``HigherToposTheory.overVertexEdgeStruct_arrowVertexInSliceOfEq,
  ``HigherToposTheory.probeEndpointSlice_pullback,
  ``HigherToposTheory.exists_compactEndpointProbePrism,
  ``HigherToposTheory.exists_liftEndpointProbeSquare,
  ``HigherToposTheory.exists_compactEndpointProbeSliceSquare,
  ``HigherToposTheory.exists_compactEndpointCounitTriangle,
  ``HigherToposTheory.exists_compactEndpointCounitPullbackSquare
]

example {C : SSet.{u}} {w₁ w₂ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {z : C _⦋0⦌} (h₁ : (arrowEndpoint C 1).app (op ⦋0⦌) w₁ = z)
    (h₂ : (arrowEndpoint C 1).app (op ⦋0⦌) w₂ = z)
    (hedge : (arrowVertexEdge w₁).edge ≠ (arrowVertexEdge w₂).edge) :
    arrowVertexInSliceOfEq w₁ h₁ ≠ arrowVertexInSliceOfEq w₂ h₂ := by
  intro hw
  apply hedge
  rw [← overVertexEdgeStruct_arrowVertexInSliceOfEq w₁ h₁,
    ← overVertexEdgeStruct_arrowVertexInSliceOfEq w₂ h₂, hw]
