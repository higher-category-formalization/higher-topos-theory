module

public import HigherToposTheory.Chapter7.WielandSquareWords
public import HigherToposTheory.Chapter7.WielandTupleLeading
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Reduction to admissible square words

For the prime-two detector in the approach to HTT Warning 7.2.2.31, words
act with their outermost square first. The Adem relations move weight to
the left, and deleting an identity square shortens the word.
-/

namespace HigherToposTheory.WielandUnstableSquares

-- Length plus the sum of indices weighted by their positions, starting at one.
private def weight : List ℕ → ℕ
  | [] => 0
  | a :: w => weight w + (a :: w).sum + 1

private theorem weight_append_lt (p : List ℕ) {u v : List ℕ}
    (hs : u.sum = v.sum) (hw : weight u < weight v) :
    weight (p ++ u) < weight (p ++ v) := by
  induction p with
  | nil => exact hw
  | cons a p ih =>
    simp only [List.cons_append, weight, List.sum_cons, List.sum_append, hs]
    omega

private theorem reduction_induction (P : List ℕ → Prop)
    (normal : ∀ w, Admissible w → P w)
    (erase : ∀ p t : List ℕ, P (p ++ t) → P (p ++ 0 :: t))
    (adem : ∀ (p : List ℕ) (a b : ℕ) (t : List ℕ), a < 2 * b →
      (∀ j : Fin (a / 2 + 1), P (p ++ (a + b - j.val) :: j.val :: t)) →
      P (p ++ a :: b :: t)) (w : List ℕ) : P w := by
  induction w using (measure weight).wf.induction with
  | h w ih =>
    suffices ∀ p t : List ℕ, w = p ++ t → Admissible t ∨ P w by
      exact (this [] w rfl).elim (normal w) id
    intro p t
    induction t generalizing p with
    | nil => exact fun _ => .inl (by simp [Admissible])
    | cons a t tail =>
      intro he
      rcases tail (p ++ [a]) (by simpa using he) with ht | h
      · by_cases ha : a = 0
        · subst a
          right
          rw [he]
          apply erase
          apply ih
          change weight _ < weight w
          rw [he]
          apply weight_append_lt p
          · simp
          · simp only [weight]
            omega
        by_cases hb : 2 * t.headD 0 ≤ a
        · exact .inl (by rw [Admissible]; exact ⟨Nat.pos_of_ne_zero ha, hb, ht⟩)
        right
        cases t with
        | nil => simp at hb
        | cons b t =>
          have hab : a < 2 * b := by simpa using hb
          rw [he]
          apply adem p a b t hab
          intro j
          apply ih
          change weight _ < weight w
          rw [he]
          apply weight_append_lt p
          · simp only [List.sum_cons]
            omega
          · simp only [weight, List.sum_cons]
            omega
      · exact .inr h

private theorem word_pair (n a b : ℕ) (t : List ℕ) (M : UnstableModule) (x : M.grade n) :
    word n (n + t.sum + b + a) (a :: b :: t) M x =
      M.sq a (n + t.sum + b) (M.sq b (n + t.sum) (word n (n + t.sum) t M x)) := by
  have e : n + (b :: t).sum = n + t.sum + b := by rw [List.sum_cons]; omega
  have h := word_cons n a (b :: t) M x
  rw [e, word_cons n b] at h
  exact h

private theorem word_unstable {n d : ℕ} {w : List ℕ} (h : ¬ Fits n w)
    (hd : n + w.sum = d) : word n d w = 0 := by
  cases w with
  | nil => simp [Fits] at h
  | cons a t =>
    simp only [Fits, List.headD_cons, List.tail_cons, not_le] at h
    rw [List.sum_cons] at hd
    rw [show d = n + t.sum + a by omega]
    funext M
    apply LinearMap.ext
    intro x
    rw [word_cons, M.unstable h]
    rfl

private theorem word_append_pair (n d : ℕ) (p : List ℕ) (a b : ℕ) (t : List ℕ)
    (M : UnstableModule) (x : M.grade n) {m : ℕ} (h : n + t.sum + b + a = m) :
    word n d (p ++ a :: b :: t) M x =
      word m d p M (M.composite a b (n + t.sum) m h (word n (n + t.sum) t M x)) := by
  subst m
  rw [word_append, show n + (a :: b :: t).sum = n + t.sum + b + a by
    simp only [List.sum_cons]; omega, word_pair]
  rfl

private theorem word_adem (n d : ℕ) (p : List ℕ) (a b : ℕ) (t : List ℕ)
    (hab : a < 2 * b) :
    word n d (p ++ a :: b :: t) =
      ∑ j : Fin (a / 2 + 1), ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) •
        word n d (p ++ (a + b - j.val) :: j.val :: t) := by
  funext M
  apply LinearMap.ext
  intro x
  rw [word_append_pair n d p a b t M x rfl]
  unfold SquareAction.composite
  simp only [M.adem a b hab, map_sum, map_smul, Finset.sum_apply,
    LinearMap.sum_apply, Pi.smul_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [word_append_pair n d p _ _ t M x (m := n + t.sum + b + a) (by omega)]

/-- On every unstable module, words from degree `n` to degree `d` are spanned
by admissible words whose outer square satisfies the instability bound. -/
public theorem word_mem_admissible_span (n d : ℕ) (w : List ℕ) :
    word n d w ∈ Submodule.span (ZMod 2)
      {T : Operations n d | ∃ u : List ℕ, Admissible u ∧ Fits n u ∧
        n + u.sum = d ∧ T = word n d u} := by
  induction w using reduction_induction with
  | normal w hw =>
    by_cases hd : n + w.sum = d
    · by_cases hf : Fits n w
      · exact Submodule.subset_span ⟨w, hw, hf, hd, rfl⟩
      · rw [word_unstable hf hd]
        exact Submodule.zero_mem _
    · rw [word_eq_zero_of_ne hd]
      exact Submodule.zero_mem _
  | erase p t ih =>
    have e : word n d (p ++ 0 :: t) = word n d (p ++ t) := by
      funext M
      apply LinearMap.ext
      intro x
      rw [word_append, word_append n d p t, List.sum_cons, zero_add]
      exact congrArg (word (n + t.sum) d p M) ((word_cons n 0 t M x).trans (M.sq_zero _ _))
    rwa [e]
  | adem p a b t hab ih =>
    rw [word_adem n d p a b t hab]
    exact Submodule.sum_smul_mem _ _ fun j _ => ih j

end HigherToposTheory.WielandUnstableSquares
