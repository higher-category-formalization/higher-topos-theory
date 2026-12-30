module

import HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialInterchange
import all Examples.WeakExponentialExponentMate

/-!
# Interchange for minimum on the four-element chain

The global unit forces the constructed left adjoint to take distinct values at
`0` and `3`. The same chosen exponential sends the original cocone on `0 ⟶ 2`
to a limit with distinct values at the two ends of the base arrow.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

private theorem movingGlobalUnit :
    ∃ (l : C ⟶ C.op) (η : AdjunctionUnitTransformation l (chosen.exponential (point 1))),
      η.IsUnit ∧ l.app (op ⦋0⦌) (point 0) ≠ l.app (op ⦋0⦌) (point 3) := by
  obtain ⟨l, η, hη⟩ := chosen.exists_exponential_unit_of_interchange interchange (point 1)
  refine ⟨l, η, hη, ?_⟩
  intro he
  have h : 3 ≤ nerveEquiv (opObjEquiv (l.app (op ⦋0⦌) (point 0))) :=
    (isPointwiseUnit_iff (η.component (point 0))).1
      (η.isPointwiseUnit_component hη _) 3 (by decide)
  rw [he] at h
  have h₃ : opObjEquiv (l.app (op ⦋0⦌) (point 3)) = point 3 := by
    exact (point_nerveEquiv _).symm.trans (congrArg point (le_antisymm (Fin.le_last _) h))
  have t : C.Edge (point 3) ((chosen.exponential (point 1)).app (op ⦋0⦌)
      (l.app (op ⦋0⦌) (point 3))) := η.component (point 3)
  rw [show l.app (op ⦋0⦌) (point 3) = opObjEquiv.symm (point 3) from
    opObjEquiv.eq_symm_apply.mpr h₃] at t
  exact (by decide : ¬ min (3 : A) 3 ≤ 1) ((exponential_edge_iff 3 3).1 ⟨t⟩)

private theorem movingInterchangeLimit :
    IsLimitDiagram (oppositeCoconeDiagram originalDiagram ≫ chosen.exponential (point 1)) ∧
    (chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point 2)) ≠
      (chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point 0)) := by
  refine ⟨chosen.isLimitDiagram_oppositeCocone_of_interchange interchange (point 1) originalDiagram
    ((isColimitDiagram_nerveCoconeDiagram_iff originalCocone).2 ⟨originalCocone_isColimit⟩), ?_⟩
  intro he
  have h := (exponential_edge_iff 3 0).2 (by decide)
  rw [← he, exponential_edge_iff] at h
  exact (by decide : ¬ min (3 : A) 2 ≤ 1) h

end WeakExponentialExponentMateExamples
