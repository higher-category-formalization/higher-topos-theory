module

import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Witnesses and negative control for `DegenerateEdgeMaps`

Following `@Yonoha`'s design note on Hub #3087
(https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3087#issuecomment-7947487813):

1. Positive witnesses: `yonedaEquiv_symm_σ_zero` and `yonedaEquiv_symm_id_edge` identify the
   degenerate and identity edges at `Bool` in `nerve (Type 0)` with `SSet.const`, and are
   compatible with postcomposition along simplicial maps.
2. Negative control: the genuine endomorphism `Bool.not` in `nerve (Type 0)` has both source and
   target vertices equal to `Bool`, yet its classifying map `Δ[1] ⟶ nerve (Type 0)` is NOT
   equal to `SSet.const (nerveEquiv.symm Bool)`.
-/

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.DegenerateEdgeMaps

private def boolVertex : (nerve (Type 0)) _⦋0⦌ :=
  nerveEquiv.symm Bool

/-- Positive witness: `Edge.id` on `Bool` in `nerve (Type 0)` classifies the constant map. -/
theorem id_edge_bool_eq_const :
    SSet.yonedaEquiv.symm (Edge.id boolVertex).edge = SSet.const boolVertex :=
  yonedaEquiv_symm_id_edge boolVertex

/-- Positive witness: postcomposition of the degenerate edge map with any simplicial map `f`
is the constant map at `f(x)`. -/
theorem yonedaEquiv_symm_σ_zero_comp {X Y : SSet.{0}} (x : X _⦋0⦌) (f : X ⟶ Y) :
    SSet.yonedaEquiv.symm (X.σ 0 x) ≫ f = SSet.const (f.app (Opposite.op ⦋0⦌) x) := by
  rw [yonedaEquiv_symm_σ_zero, SSet.const_comp]

/-- The non-identity loop `Bool.not : Bool ⟶ Bool` as an edge in `nerve (Type 0)` with both
source and target equal to `boolVertex`. -/
private def notEdge : Edge boolVertex boolVertex :=
  nerve.edgeMk (TypeCat.ofHom Bool.not)

/-- Negative control: `notEdge` has the same source and target vertex `Bool`, yet its
classifying map `Δ[1] ⟶ nerve (Type 0)` differs from `SSet.const boolVertex`. -/
theorem notEdge_ne_const :
    (nerve (Type 0)).δ 1 notEdge.edge = boolVertex ∧
    (nerve (Type 0)).δ 0 notEdge.edge = boolVertex ∧
    SSet.yonedaEquiv.symm notEdge.edge ≠ SSet.const boolVertex := by
  refine ⟨notEdge.src_eq, notEdge.tgt_eq, fun h ↦ ?_⟩
  have h1 : notEdge.edge = (Edge.id boolVertex).edge := by
    rw [← yonedaEquiv_symm_id_edge] at h
    exact SSet.yonedaEquiv.symm.injective h
  have hEdge : notEdge = Edge.id boolVertex := Edge.ext h1
  have hMk : nerve.edgeMk (TypeCat.ofHom Bool.not) = nerve.edgeMk (𝟙 (Bool : Type 0)) := by
    simpa [notEdge, boolVertex] using hEdge
  have hNot : (TypeCat.ofHom Bool.not : (Bool : Type 0) ⟶ Bool) = 𝟙 Bool := by
    have hHom := congrArg nerve.homEquiv hMk
    rwa [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at hHom
  have hFalse : Bool.not false = false := congrArg (fun f : (Bool : Type 0) ⟶ Bool ↦ f false) hNot
  cases hFalse

end HigherToposTheory.Examples.DegenerateEdgeMaps
