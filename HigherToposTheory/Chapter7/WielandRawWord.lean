module

public import HigherToposTheory.Chapter7.WielandSquareWords

/-!
# Words of squares before imposing the Adem relations

The induction on the left index for HTT Warning 7.2.2.31 compares an arbitrary
square action with a test module. Evaluating the same word on both sides must
use only the squares, since the induction supplies just the smaller relations.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Evaluate the tail before applying the head square. Return zero if the
requested degree differs from the natural output degree. -/
@[expose] public noncomputable def rawWord (M : SquareAction) (n D : ℕ) (w : List ℕ) :
    M.grade n →ₗ[ZMod 2] M.grade D :=
  match w with
  | [] => if h : n = D then h ▸ (LinearMap.id : M.grade n →ₗ[ZMod 2] M.grade n) else 0
  | k :: t => if h : n + t.sum + k = D then
      (h ▸ M.sq k (n + t.sum) : M.grade (n + t.sum) →ₗ[ZMod 2] M.grade D).comp
        (rawWord M n (n + t.sum) t)
    else 0

@[simp] public theorem rawWord_nil (M : SquareAction) (n : ℕ) (x : M.grade n) :
    rawWord M n n [] x = x := by
  simp [rawWord]

public theorem rawWord_cons (M : SquareAction) (n k : ℕ) (w : List ℕ) (x : M.grade n) :
    rawWord M n (n + w.sum + k) (k :: w) x =
      M.sq k (n + w.sum) (rawWord M n (n + w.sum) w x) := by
  simp [rawWord]

/-- On an unstable module this recovers the operations used by the tuple tests. -/
public theorem rawWord_eq_word (M : UnstableModule) (n D : ℕ) (w : List ℕ) (x : M.grade n) :
    rawWord M.toSquareAction n D w x = word n D w M x := by
  induction w generalizing D with
  | nil => simp [rawWord, word]
  | cons k t ih =>
    simp only [rawWord, word]
    split <;> simp [ih]

end HigherToposTheory.WielandTower
