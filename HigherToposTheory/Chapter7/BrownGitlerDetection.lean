module

public import HigherToposTheory.Chapter7.WielandSquareWords

/-!
# Word detection for Brown–Gitler modules

For the Sullivan argument in HTT Warning 7.2.2.31, uniqueness in the Brown–Gitler
representing property follows from detection by words of squares. This argument
works for any target with a detecting functional, independently of existence.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

/-- The values of a single functional after all words distinguish elements in each grade. -/
def Detects (n : ℕ) (J : UnstableModule) (e : J.grade n →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ k (x y : J.grade k), (∀ w, e (word k n w J x) = e (word k n w J y)) → x = y

variable {M N J : UnstableModule}

/-- Square-compatible maps commute with words, including at a mismatched output degree. -/
theorem map_word (f : M.Hom N) (k n : ℕ) (w : List ℕ) (x : M.grade k) :
    f.map n (word k n w M x) = word k n w N (f.map k x) := by
  induction w generalizing n with
  | nil =>
    by_cases h : k = n
    · subst n
      rw [word_nil, word_nil]
    · simp [word, h]
  | cons i w ih =>
    by_cases h : k + w.sum + i = n
    · subst n
      rw [word_cons, word_cons, f.comm_sq, ih]
    · simp [word, h]

variable {n : ℕ} {e : J.grade n →ₗ[ZMod 2] ZMod 2}

/-- The degree-`n` functional on the source determines the entire morphism. -/
theorem Detects.eval_injective (h : Detects n J e) (M : UnstableModule) :
    Function.Injective (fun f : M.Hom J => e.comp (f.map n)) := by
  intro f g he
  have hm : f.map = g.map := by
    funext k
    apply LinearMap.ext
    intro x
    apply h k
    intro w
    rw [← map_word, ← map_word]
    exact LinearMap.congr_fun he (word k n w M x)
  cases f
  cases g
  cases hm
  rfl

/-- Precompose a morphism into the target by a square-compatible map. -/
def precomp (i : M.Hom N) (f : N.Hom J) : M.Hom J where
  map k := (f.map k).comp (i.map k)
  comm_sq a k x := by simp only [LinearMap.comp_apply, i.comm_sq, f.comm_sq]

/-- Evaluation is natural in the source, even without the detection hypothesis. -/
theorem eval_precomp (e : J.grade n →ₗ[ZMod 2] ZMod 2) (i : M.Hom N) (f : N.Hom J) :
    e.comp ((precomp i f).map n) = (e.comp (f.map n)).comp (i.map n) := rfl

end HigherToposTheory.WielandUnstableSquares.BrownGitler
