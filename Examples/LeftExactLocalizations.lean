module

import HigherToposTheory.Chapter6.LeftExactLocalizations
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import LeanFormalizations.Quasicategories.CartesianInverseEdges

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

private abbrev walkingArrow := (Δ[1] : SSet.{0})
private abbrev walkingPoint := (Δ[0] : SSet.{0})

private def collapse : walkingArrow ⟶ walkingPoint := stdSimplex.isTerminalObj₀.from _

private theorem all_inverted (f : (Δ[1] : SSet.{0}) ⟶ walkingArrow) : f ∈ invertedArrows collapse := by
  let x : walkingPoint _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h : f ≫ collapse = SSet.yonedaEquiv.symm (Edge.id x).edge :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ⟨(Edge.InvStruct.invStructId x).ofEq (by rw [Edge.mk'_edge, h, Equiv.apply_symm_apply])⟩

private def sameColumns : walkingArrow ⟶ (ihom walkingArrow).obj walkingArrow :=
  SSet.const ((arrowVertexEquiv walkingArrow).symm (𝟙 walkingArrow))

private theorem sameColumns_edge (i : Fin 2) :
    arrowVertexEquiv walkingArrow (SSet.yonedaEquiv (stdSimplex.δ i ≫ sameColumns)) = 𝟙 walkingArrow := by
  rw [sameColumns, SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

private theorem sameColumns_limit : IsLimitDiagram (arrowCoherentSquare sameColumns) := by
  let : walkingArrow.Quasicategory := quasicategory_stdSimplex 1
  let p := arrowEndpoint walkingArrow 1
  let : SSet.InnerFibration p := arrowTarget_innerFibration
  apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram sameColumns).1
  apply (isCartesianEdge_iff_shared p sameColumns).2
  let x := (arrowVertexEquiv walkingArrow).symm (𝟙 walkingArrow)
  have hx : sameColumns = SSet.yonedaEquiv.symm (Edge.id x).edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge]
    rfl
  rw [hx]
  exact LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct p _
    ⟨Edge.InvStruct.invStructId x⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both columns of the supplied pullback square are the original walking
arrow. Pullback stability under collapse carries inversion of the right
column to inversion of the left column. -/
example : IsPullbackSquare (uncurry sameColumns) ∧
    SSet.ι₀ ≫ uncurry sameColumns = 𝟙 walkingArrow ∧
    SSet.ι₁ ≫ uncurry sameColumns = 𝟙 walkingArrow ∧
    SSet.ι₀ ≫ uncurry sameColumns ∈ invertedArrows collapse := by
  have hSquare : IsPullbackSquare (uncurry sameColumns) := by
    rw [IsPullbackSquare, pullbackChart, Category.assoc, ← arrowCoherentSquare_eq]
    exact sameColumns_limit
  have hStable : IsPullbackStableArrowClass (invertedArrows collapse) :=
    fun _ _ _ ↦ all_inverted _
  refine ⟨hSquare, ?_, ?_, (isPullbackStable_invertedArrows_iff collapse).1 hStable
    _ hSquare (all_inverted _)⟩
  · exact (arrowClassEdge_eq sameColumns 1).symm.trans (sameColumns_edge 1)
  · exact (arrowClassEdge_eq sameColumns 0).symm.trans (sameColumns_edge 0)
