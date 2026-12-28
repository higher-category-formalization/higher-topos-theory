module

public import HigherToposTheory.Chapter7.BrownGitlerDetection

/-!
# Finite grades from Brown–Gitler word detection

On the Sullivan route to HTT Warning 7.2.2.31, detection in degree `n` bounds the
support and size of each grade independently of the construction of the module.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

variable {n : ℕ} {J : UnstableModule} {e : J.grade n →ₗ[ZMod 2] ZMod 2}

/-- Above the detecting degree every word misses its target. -/
theorem Detects.subsingleton_grade (h : Detects n J e) {k : ℕ} (hk : n < k) :
    Subsingleton (J.grade k) := by
  constructor
  intro x y
  apply h k x y
  intro w
  rw [word_eq_zero_of_ne (show k + w.sum ≠ n by omega)]
  rfl

/-- The empty word and the positive squares allowed by instability determine an
element. Each of these squares lands in a strictly higher grade, so descending
induction gives finiteness even though the set of all words is infinite. -/
theorem Detects.finite_grade (h : Detects n J e) (k : ℕ) : Finite (J.grade k) := by
  induction hd : n + 1 - k using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    by_cases hk : n < k
    · have := h.subsingleton_grade hk
      infer_instance
    have : ∀ i : Fin k, Finite (J.grade (k + (i.val + 1))) :=
      fun i => ih (n + 1 - (k + (i.val + 1))) (by omega) (k + (i.val + 1)) rfl
    let f : J.grade k → ZMod 2 × (∀ i : Fin k, J.grade (k + (i.val + 1))) :=
      fun x => (e (word k n [] J x), fun i => J.sq (i.val + 1) k x)
    apply Finite.of_injective f
    intro x y hxy
    apply h k x y
    intro w
    induction w using List.reverseRecOn with
    | nil => exact congrArg Prod.fst hxy
    | append_singleton w i hw =>
      rw [word_append_singleton, word_append_singleton]
      cases i with
      | zero =>
        rw [J.sq_zero, J.sq_zero]
        exact hw
      | succ i =>
        by_cases hi : i < k
        · have hs : J.sq (i + 1) k x = J.sq (i + 1) k y :=
            congrFun (congrArg Prod.snd hxy) ⟨i, hi⟩
          rw [hs]
        · rw [J.unstable (show k < i + 1 by omega), J.unstable (show k < i + 1 by omega)]

end HigherToposTheory.WielandUnstableSquares.BrownGitler
