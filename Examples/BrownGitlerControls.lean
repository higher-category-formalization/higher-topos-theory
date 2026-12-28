module

import HigherToposTheory.Chapter7.BrownGitlerDual
import HigherToposTheory.Chapter7.WielandPolynomialSquares

/-!
# Polynomial tests for Brown–Gitler duality

The scalar in the degree-`n` copy of `ZMod 2` is the coefficient of `t^n`.
In degree two the map representing coefficient extraction also detects `t`
through its first square.
-/



namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

-- A map is uniquely specified by the value on t^n, for either scalar.
private theorem polynomial_test (n : ℕ) (a : ZMod 2) :
    ∃! f : polynomialModule.Hom (representer n), evaluation n (f.map n (1 : ZMod 2)) = a := by
  have h := (dualEquiv n polynomialModule).bijective
  obtain ⟨f, hf⟩ := h.surjective (a • (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2))
  have ha : evaluation n (f.map n (1 : ZMod 2)) = a := by
    exact (LinearMap.congr_fun hf (1 : ZMod 2)).trans (mul_one a)
  refine ⟨f, ha, fun g hg => h.injective ?_⟩
  exact LinearMap.ext_ring (hg.trans ha.symm)

-- The constant polynomial survives in J(0).
example :
    ∃ x : (representer 0).grade 0, evaluation 0 x = 1 ∧ x ≠ 0 := by
  obtain ⟨f, hf, _⟩ := polynomial_test 0 1
  exact ⟨_, hf, fun hz => one_ne_zero (hf.symm.trans (by rw [hz, map_zero]))⟩

-- In J(2), the image of t has a nonzero first square detected by evaluation.
example :
    ∃ x : (representer 2).grade 1, x ≠ 0 ∧ (representer 2).sq 1 1 x ≠ 0 ∧
      evaluation 2 ((representer 2).sq 1 1 x) = 1 := by
  obtain ⟨f, hf, _⟩ := polynomial_test 2 1
  have ht : polynomialModule.sq 1 1 (1 : ZMod 2) = (1 : ZMod 2) := by
    change (Nat.choose 1 1 : ZMod 2) * 1 = 1
    simp
  have he : evaluation 2 ((representer 2).sq 1 1 (f.map 1 (1 : ZMod 2))) = 1 := by
    rw [← f.comm_sq 1 1 (1 : ZMod 2), ht]
    exact hf
  have hs : (representer 2).sq 1 1 (f.map 1 (1 : ZMod 2)) ≠ 0 :=
    fun hz => one_ne_zero (he.symm.trans (by rw [hz, map_zero]))
  exact ⟨_, fun hz => hs (by rw [hz, map_zero]), hs, he⟩

-- No word can carry degree zero to degree one. Its first positive square
-- kills the input, even if preceded by arbitrarily many identity squares.
example : Subsingleton ((representer 1).grade 0) := by
  constructor
  intro x y
  apply detects 1 0
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [word]
  | append_singleton w i ih =>
    rw [word_append_singleton, word_append_singleton]
    cases i with
    | zero =>
      rw [(representer 1).sq_zero, (representer 1).sq_zero]
      exact ih
    | succ i => simp only [(representer 1).unstable (Nat.succ_pos i)]

end HigherToposTheory.WielandUnstableSquares.BrownGitler
