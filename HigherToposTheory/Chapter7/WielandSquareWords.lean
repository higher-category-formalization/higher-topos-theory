module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.Algebra.Module.Pi

/-!
# Words of squares on unstable modules

For the polynomial extension problem in the Wieland example (HTT Warning 7.2.2.31),
words with a common input and output degree must be comparable on every module.
We read the outermost square first and extend each operation by zero to other outputs.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Families of linear maps with fixed input and output degrees. -/
abbrev Operations (n d : ℕ) := ∀ M : UnstableModule, M.grade n →ₗ[ZMod 2] M.grade d

/-- Apply the tail at its natural degree, then transport the outer square to degree
`d` if it matches. The empty word acts by the identity in degree `n`. -/
def word (n d : ℕ) (w : List ℕ) : Operations n d :=
  match w with
  | [] => fun M => if h : n = d then h ▸ (LinearMap.id : M.grade n →ₗ[ZMod 2] M.grade n)
      else 0
  | k :: t => fun M => if h : n + t.sum + k = d then
      (h ▸ M.sq k (n + t.sum) : M.grade (n + t.sum) →ₗ[ZMod 2] M.grade d).comp
        (word n (n + t.sum) t M)
    else 0

@[simp] theorem word_nil (n : ℕ) (M : UnstableModule) (x : M.grade n) :
    word n n [] M x = x := by
  simp [word]

theorem word_cons (n k : ℕ) (w : List ℕ) (M : UnstableModule) (x : M.grade n) :
    word n (n + w.sum + k) (k :: w) M x =
      M.sq k (n + w.sum) (word n (n + w.sum) w M x) := by
  simp [word]

@[simp] theorem word_singleton (n k : ℕ) (M : UnstableModule) (x : M.grade n) :
    word n (n + k) [k] M x = M.sq k n x := by
  simp [word]
  rfl

theorem word_eq_zero_of_ne {n d : ℕ} {w : List ℕ} (h : n + w.sum ≠ d) :
    word n d w = 0 := by
  funext M
  cases w with
  | nil => simp [word, show n ≠ d by simpa using h]
  | cons k t =>
    rw [List.sum_cons] at h
    simp [word, show n + t.sum + k ≠ d by omega]

/-- Split a word at the natural output degree of its suffix, even if the requested
final degree is wrong. -/
theorem word_append (n d : ℕ) (u v : List ℕ) (M : UnstableModule) (x : M.grade n) :
    word n d (u ++ v) M x =
      word (n + v.sum) d u M (word n (n + v.sum) v M x) := by
  induction u generalizing d with
  | nil =>
    rw [List.nil_append]
    by_cases h : n + v.sum = d
    · subst d
      rw [word_nil]
    · rw [word_eq_zero_of_ne h, word_eq_zero_of_ne (w := []) (by simpa using h)]
      rfl
  | cons k u ih =>
    have e : n + (u ++ v).sum = n + v.sum + u.sum := by
      rw [List.sum_append]
      omega
    rw [List.cons_append]
    by_cases h : n + (u ++ v).sum + k = d
    · subst d
      rw [word_cons, ih, e, word_cons]
    · rw [word_eq_zero_of_ne (w := k :: (u ++ v)) (by rw [List.sum_cons]; omega),
        word_eq_zero_of_ne (w := k :: u) (by rw [List.sum_cons]; omega)]
      rfl

/-- Appending a square on the right precomposes the operation by that square. -/
theorem word_append_singleton (n d : ℕ) (w : List ℕ) (k : ℕ)
    (M : UnstableModule) (x : M.grade n) :
    word n d (w ++ [k]) M x = word (n + k) d w M (M.sq k n x) := by
  rw [word_append]
  change word (n + k) d w M (word n (n + k) [k] M x) = _
  rw [word_singleton]

end HigherToposTheory.WielandUnstableSquares
