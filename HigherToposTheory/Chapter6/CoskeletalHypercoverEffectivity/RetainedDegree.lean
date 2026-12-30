module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.LowerDegree
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import all HigherToposTheory.Chapter6.SimplicialCoskeleton

/-!
# The original unit in retained degrees

Below the successor of the cutoff, the evaluated original coskeleton unit is an
equivalence (HTT 6.5.3.9: `fₘ` is an equivalence for `m < n`).
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.CoskeletalHypercoverEffectivity
open HigherToposTheory.SimplicialCoskeleton
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The checked retained-degree provider applies to the exact raised component
used by the successor Čech realization. -/
theorem isIso_raisedComponent_of_lt_succ {X : SSet.{u}} [X.Quasicategory]
    {n : ℕ} (R : MatchingAdjunction (n : ℕ) X) (U : SimplicialObjectIn X)
    {m : ℕ} (hm : m < n + 1) :
    IsIso (HomotopyCategory.homMk (R.raisedComponent U m)) := by
  let x := simplexDegreeVertex.{u} m
  have hx : diagramDegreeAtMost (n : ℕ) (HomotopyCategory.mk x) := by
    rw [diagramDegreeAtMost, PointwiseKanExtension.oppositeObjectProperty_mk]
    change (↑m : WithBot ℕ) ≤ (n : ℕ)
    exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ hm)
  let y : (truncatedIndex (n : ℕ)) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
  have hy := FiniteMatchingComparison.isIso_unitComponent_at_retainedDegree
    (inclusion (n : ℕ)) R.right.restriction_eq R.unit R.isUnit (functionSpaceVertexEquiv _ X U) y
  have hEdge :
      (((R.unit.component (functionSpaceVertexEquiv _ X U)).map
        (evalAtVertex ((inclusion _).app (op ⦋0⦌) y) X))).edge =
      (R.raisedComponent U m).edge := by
    rw [MatchingAdjunction.raisedComponent_edge]
    change _ = (diagramEvaluation (SSet.const x) X).app (op ⦋1⦌)
      (R.unit.component (functionSpaceVertexEquiv _ X U)).edge
    rw [diagramEvaluation_const_eq_evalAtVertex]
    rfl
  exact isIso_homMk_of_edge_eq _ _ hEdge hy

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
