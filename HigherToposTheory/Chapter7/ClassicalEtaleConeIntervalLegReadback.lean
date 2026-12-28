module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedConeInterval
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointCone

/-! Evaluation of a comparison on colimit cone legs. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisTestSpaceNaturality HoyoisEquivalenceRecognition

universe v

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def coneIntervalEndpoint {T V : SSet.{v}} {q₀ q₁ r₀ r₁ : T ⟶ V}
    {H : SSet.Homotopy q₀ q₁} {K : SSet.Homotopy r₀ r₁}
    (t : Edge (functionSpaceVertexEquiv _ _ (coefficientInterval H))
      (functionSpaceVertexEquiv _ _ (coefficientInterval K))) (i : Fin 2) :
    Edge (functionSpaceVertexEquiv _ _ (![q₀, q₁] i))
      (functionSpaceVertexEquiv _ _ (![r₀, r₁] i)) :=
  (functionSpaceEdgeValue t (stdSimplex.obj₀Equiv.symm i)).ofEq
    ((Equiv.symm_apply_eq _).mp (coefficientInterval_vertex H i))
    ((Equiv.symm_apply_eq _).mp (coefficientInterval_vertex K i))

private theorem coneIntervalEndpoint_edge {T V : SSet.{v}} {q₀ q₁ r₀ r₁ : T ⟶ V}
    {H : SSet.Homotopy q₀ q₁} {K : SSet.Homotopy r₀ r₁}
    (t : Edge (functionSpaceVertexEquiv _ _ (coefficientInterval H))
      (functionSpaceVertexEquiv _ _ (coefficientInterval K))) (i : Fin 2) :
    (coneIntervalEndpoint t i).edge = (t.map (arrowEndpoint _ i)).edge := rfl

private def coneComparisonApex {T V : SSet.{v + 1}} {q r : simplicialRightCone T ⟶ V}
    (s : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r)) :
    Edge (colimitConeApex q) (colimitConeApex r) :=
  (functionSpaceEdgeValue s (simplicialRightConeVertex T)).ofEq
    (SSet.yonedaEquiv_comp _ q).symm (SSet.yonedaEquiv_comp _ r).symm

/-- Reading a comparison of the original cones at their apices keeps the original
comparison on every base leg. -/
private theorem coneComparison_readsLegs {T V : SSet.{v + 1}}
    {q r : simplicialRightCone T ⟶ V}
    (s : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r))
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram q))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram r)))
    (h : (s.map ((MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app V)).edge = e.edge) :
    ∀ j : T _⦋0⦌,
      homMk (colimitConeLeg q j) ≫ homMk (coneComparisonApex s) =
        homMk (functionSpaceEdgeValue e j) ≫ homMk (colimitConeLeg r j) := by
  intro j
  let k := simplicialRightConeVertex T
  have hq : q.app (op ⦋0⦌) k = colimitConeApex q := (SSet.yonedaEquiv_comp _ _).symm
  have hr : r.app (op ⦋0⦌) k = colimitConeApex r := (SSet.yonedaEquiv_comp _ _).symm
  have hStage : functionSpaceEdgeValue s ((simplicialRightConeDiagram.app T).app (op ⦋0⦌) j) =
      functionSpaceEdgeValue e j := by
    apply Edge.ext
    rw [functionSpaceEdgeValue_edge, functionSpaceEdgeValue_edge, ← h]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (evalAtVertex_pre (simplicialRightConeDiagram.app T) j) (op ⦋1⦌)) s.edge).symm
  rw [← hStage]
  exact homMk_square_readback rfl hq rfl hr _ _ rfl rfl
    (functionSpaceEdgeValue_naturality s (rightConeEdge j))

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
