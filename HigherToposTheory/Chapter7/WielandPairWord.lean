module

public import HigherToposTheory.Chapter7.WielandPairAction
public import HigherToposTheory.Chapter7.WielandRawWord

/-!
# Evaluating square words on pairs

In the argument for HTT Warning 7.2.2.31, pairing a class with the tuple test
vector lets us track both evaluations without assuming the Adem relations.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Words act componentwise, including when the requested output degree is wrong. -/
public theorem pair_word (M N : SquareAction) (n D : ℕ) (w : List ℕ)
    (x : M.grade n) (y : N.grade n) :
    rawWord (pairAction M N) n D w (x, y) = (rawWord M n D w x, rawWord N n D w y) := by
  induction w generalizing D with
  | nil =>
    by_cases h : n = D
    · subst D
      erw [rawWord_nil, rawWord_nil, rawWord_nil]
    · simp only [rawWord, dite_eq_right h]
      rfl
  | cons k w ih =>
    by_cases h : n + w.sum + k = D
    · subst D
      erw [rawWord_cons, rawWord_cons, rawWord_cons, ih]
      rfl
    · simp only [rawWord, dite_eq_right h]
      rfl

end HigherToposTheory.WielandTower
