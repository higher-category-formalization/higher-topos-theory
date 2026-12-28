module

public import HigherToposTheory.Chapter7.WielandInverseTotal
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Expanding the inverse total square in words

For the polynomial extension problem in HTT Warning 7.2.2.31, the detector
must compare operations on every unstable module at once. We expand both
sides in the span of words before imposing any admissibility conditions.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

private theorem comp_sq_mem_word_span {D n k : ℕ} {T : Operations (n + k) D}
    (hT : T ∈ Submodule.span (ZMod 2) (Set.range (word (n + k) D))) :
    (fun M : UnstableModule => (T M).comp (M.sq k n)) ∈
      Submodule.span (ZMod 2) (Set.range (word n D)) := by
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨w, rfl⟩ := h
    apply Submodule.subset_span
    exact ⟨w ++ [k], funext fun M => LinearMap.ext fun x => word_append_singleton n D w k M x⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => exact Submodule.smul_mem _ a ha

/-- Each row entry is a linear combination of square words, uniformly in the module. -/
theorem inverseOp_mem_word_span (D n : ℕ) :
    inverseOp D n ∈ Submodule.span (ZMod 2) (Set.range (word n D)) := by
  rcases lt_trichotomy n D with h | rfl | h
  · have step : inverseOp D n = ∑ j ∈ Finset.Icc 1 (D - n),
        (fun M : UnstableModule => (inverseOp D (n + j) M).comp (M.sq j n)) := by
      funext M
      apply LinearMap.ext
      intro x
      rw [Finset.sum_apply, LinearMap.sum_apply]
      exact inverse_step h M x
    rw [step]
    apply Submodule.sum_mem
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).1
    exact comp_sq_mem_word_span (inverseOp_mem_word_span D (n + j))
  · apply Submodule.subset_span
    exact ⟨[], funext fun M => LinearMap.ext fun x =>
      (word_nil n M x).trans (inverse_self n M x).symm⟩
  · rw [inverse_above h]
    exact Submodule.zero_mem _
termination_by D - n
decreasing_by omega

/-- Precomposing an inverse entry with a square keeps it in the word span. -/
theorem inverseOp_comp_sq_mem_word_span (D n k : ℕ) :
    (fun M : UnstableModule => (inverseOp D (n + k) M).comp (M.sq k n)) ∈
      Submodule.span (ZMod 2) (Set.range (word n D)) :=
  comp_sq_mem_word_span (inverseOp_mem_word_span D (n + k))

end HigherToposTheory.WielandUnstableSquares
