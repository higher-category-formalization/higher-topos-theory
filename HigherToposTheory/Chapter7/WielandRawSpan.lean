module

public import HigherToposTheory.Chapter7.WielandRawWord
public import HigherToposTheory.Chapter7.WielandTupleLeading
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Admissible words on a square action

In the smaller-index induction for HTT Warning 7.2.2.31, the reduced words
are admissible. Instability alone lets us discard those that fail to fit
the input degree before applying the tuple tests.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The span in degree `D` of the fitting admissible words applied to `x`. -/
@[expose] public noncomputable def rawSpan (M : SquareAction) (n D : ℕ) (x : M.grade n) :
    Submodule (ZMod 2) (M.grade D) :=
  Submodule.span (ZMod 2) {y | ∃ w : List ℕ, Admissible w ∧ Fits n w ∧
    n + w.sum = D ∧ y = rawWord M n D w x}

/-- An admissible word belongs to the span even when its outer square vanishes
by instability. -/
public theorem rawWord_mem (M : SquareAction) (n D : ℕ) (w : List ℕ) (x : M.grade n)
    (ha : Admissible w) (hd : n + w.sum = D) : rawWord M n D w x ∈ rawSpan M n D x := by
  by_cases hf : Fits n w
  · exact Submodule.subset_span ⟨w, ha, hf, hd, rfl⟩
  cases w with
  | nil => simp [Fits] at hf
  | cons k t =>
    simp only [Fits, List.headD_cons, List.tail_cons, not_le] at hf
    rw [List.sum_cons] at hd
    rw [show D = n + t.sum + k by omega, rawWord_cons, M.unstable hf]
    exact Submodule.zero_mem _

end HigherToposTheory.WielandTower
