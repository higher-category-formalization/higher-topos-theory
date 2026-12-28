module

public import HigherToposTheory.Chapter7.BrownGitlerModule
public import HigherToposTheory.Chapter7.BrownGitlerDetection

/-!
# The Brown–Gitler representing property

For the Sullivan argument in HTT Warning 7.2.2.31, the prime-two module `J(n)`
represents the dual of degree `n`. Evaluation at the empty word recovers the
original functional. Applying words before evaluation recovers every coordinate
of a record, which gives uniqueness.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

/-- The universal functional reads the empty word in degree `n`. -/
def evaluation (n : ℕ) : (representer n).grade n →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj []).comp (grade n n).subtype

/-- Evaluating the classifying morphism recovers its defining functional. -/
theorem evaluation_classify (n : ℕ) (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2) :
    (evaluation n).comp ((classify n M φ).map n) = φ := by
  apply LinearMap.ext
  intro x
  change φ (word n n [] M x) = φ x
  rw [word_nil]

/-- Evaluation after a word reads the corresponding coordinate in any grade. -/
theorem evaluation_word (n k : ℕ) (w : List ℕ) (x : (representer n).grade k) :
    evaluation n (word k n w (representer n) x) = x.val w := by
  let coord : grade n k →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj w).comp (grade n k).subtype
  let readWord : grade n k →ₗ[ZMod 2] ZMod 2 :=
    (evaluation n).comp (word k n w (representer n))
  change readWord x = coord x
  induction x using grade_induction n k with
  | gen M φ y =>
    change evaluation n (word k n w (representer n) ((classify n M φ).map k y)) = _
    rw [← map_word]
    exact LinearMap.congr_fun (evaluation_classify n M φ) (word k n w M y)
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, hx]

/-- Words followed by evaluation separate elements of `J(n)`. -/
theorem detects (n : ℕ) : Detects n (representer n) (evaluation n) := by
  intro k x y h
  apply Subtype.ext
  funext w
  simpa only [evaluation_word] using h w

/-- Maps to `J(n)` correspond naturally to linear functionals in degree `n`. -/
def dualEquiv (n : ℕ) (M : UnstableModule) :
    M.Hom (representer n) ≃ (M.grade n →ₗ[ZMod 2] ZMod 2) where
  toFun f := (evaluation n).comp (f.map n)
  invFun := classify n M
  left_inv _ := (detects n).eval_injective M (evaluation_classify n M _)
  right_inv := evaluation_classify n M

theorem dualEquiv_apply (n : ℕ) (M : UnstableModule) (f : M.Hom (representer n)) :
    dualEquiv n M f = (evaluation n).comp (f.map n) := rfl

/-- Precomposition corresponds to pulling back the degree-`n` functional. -/
theorem dualEquiv_precomp (n : ℕ) {M N : UnstableModule} (i : M.Hom N)
    (f : N.Hom (representer n)) :
    dualEquiv n M (precomp i f) = (dualEquiv n N f).comp (i.map n) :=
  eval_precomp (evaluation n) i f

end HigherToposTheory.WielandUnstableSquares.BrownGitler
