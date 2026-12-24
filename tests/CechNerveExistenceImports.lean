module

import HigherToposTheory.Chapter6.CechNerveExistence

/-! The module alone exposes the pullback hypotheses, the existence of Čech nerves and the
effective-epimorphism API they feed into, and the names of the new results resolve. -/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

variable {C : SSet.{u}} [C.Quasicategory] {c d : C _⦋0⦌}

/-- With pullbacks, a chosen Čech nerve of `f` decides whether `f` is an effective epimorphism. -/
example (hC : IsCartesianFibration (arrowEndpoint C 1)) (f : SSet.Edge c d) :
    ∃ V : AugmentedSimplicialObjectIn C,
      IsCechNerveOf V f ∧ (IsEffectiveEpimorphism f ↔ IsSimplicialResolution V) := by
  obtain ⟨V, hV⟩ := exists_isCechNerveOf_of_hasPullbacks hC f
  exact ⟨V, hV, hV.isEffectiveEpimorphism_iff⟩

example : List Lean.Name :=
  [``admitsPushouts_op_of_cospanLimits, ``admitsPushouts_op_of_hasPullbacks,
    ``exists_isCechNerveOf_of_admitsPushouts_op, ``exists_isCechNerveOf_of_cospanLimits,
    ``exists_isCechNerveOf_of_hasPullbacks, ``isEffectiveEpimorphism_iff_forall_of_hasPullbacks]
