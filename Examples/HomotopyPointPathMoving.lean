module

import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths

open scoped Topology unitInterval

namespace HigherToposTheory.Examples.HomotopyPointPathMoving

noncomputable section

private def z : C(ℝ, ℝ) := ContinuousMap.const ℝ 0

private def H : (z.comp z).Homotopy (ContinuousMap.id ℝ) where
  toFun p := (p.1 : ℝ) * p.2
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  map_zero_left x := by simp [z]
  map_one_left x := by simp

/-- The traced path starts at zero and ends at the original (nonzero) point. -/
theorem moving_endpoints :
    (H.evalAt 1) 0 = 0 ∧ (H.evalAt 1) 1 = 1 := by
  constructor
  · simpa [z] using (H.evalAt (1 : ℝ)).source
  · simpa using (H.evalAt (1 : ℝ)).target

/-- The actual map is not surjective, although it is a homotopy equivalence. -/
theorem constant_not_surjective : ¬ Function.Surjective z := by
  intro h
  obtain ⟨x, hx⟩ := h 1
  simp [z] at hx

/-- Use both genuinely moving homotopies in the unchanged public theorem. -/
theorem constant_weak_equivalence : IsWeakHomotopyEquivalence z :=
  isWeakHomotopyEquivalence_of_homotopyInverse z z H H

end
end HigherToposTheory.Examples.HomotopyPointPathMoving
