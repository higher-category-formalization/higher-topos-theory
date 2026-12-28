module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The degree-two Adem comparison on triangles

Each digit in a face index labels a vertex in its test simplex. The
correction has degree five and both composites have degree six.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- Evaluate a degree-two cochain at three ordered vertices of a simplex.
The zero extension keeps the formulas independent of the ambient dimension. -/
def triVal {N : ℕ} {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2) (β : ⦋N⦌ ⟶ m)
    (i j k : ℕ) : ZMod 2 :=
  if h : i < j ∧ j < k ∧ k ≤ N then
    c (SimplexCategory.mkHom
      (⟨![⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega⟩ : Fin 3 →o Fin (N+1)) ≫ β)
  else 0

/-- The nine terms of the correction on a five-simplex. -/
def twoCorrection (v : ℕ → ℕ → ℕ → ZMod 2) : ZMod 2 :=
  v 0 1 3 * v 0 1 3 * v 1 2 3 * v 3 4 5 +
  v 0 1 3 * v 0 1 5 * v 1 2 3 * v 3 4 5 +
  v 0 1 5 * v 0 1 5 * v 1 2 3 * v 3 4 5 +
  v 0 1 2 * v 0 2 3 * v 0 2 3 * v 3 4 5 +
  v 0 1 2 * v 0 2 3 * v 0 2 5 * v 3 4 5 +
  v 0 1 3 * v 0 3 5 * v 1 2 3 * v 3 4 5 +
  v 0 1 2 * v 0 2 3 * v 0 3 5 * v 3 4 5 +
  v 0 1 3 * v 1 2 3 * v 1 3 5 * v 3 4 5 +
  v 0 1 2 * v 0 4 5 * v 0 4 5 * v 2 3 4

/-- The face expansion of the double second square. -/
def twoLeft (v : ℕ → ℕ → ℕ → ZMod 2) : ZMod 2 :=
  v 0 1 2 * v 2 3 4 * v 0 1 4 * v 4 5 6 +
  v 0 2 3 * v 3 4 5 * v 0 1 2 * v 2 5 6 +
  v 0 3 4 * v 4 5 6 * v 0 1 2 * v 2 3 6 +
  v 0 1 2 * v 2 3 4 * v 1 2 4 * v 4 5 6 +
  v 0 1 3 * v 3 4 5 * v 1 2 3 * v 3 5 6 +
  v 0 1 4 * v 4 5 6 * v 1 2 3 * v 3 4 6 +
  v 0 1 2 * v 2 3 4 * v 2 3 4 * v 4 5 6 +
  v 0 1 2 * v 2 4 5 * v 2 3 4 * v 4 5 6 +
  v 0 1 2 * v 2 5 6 * v 2 3 4 * v 4 5 6

/-- The face expansion of the third square after the first. -/
def twoRight (v : ℕ → ℕ → ℕ → ZMod 2) : ZMod 2 :=
  v 0 2 3 * v 0 1 2 * v 3 5 6 * v 3 4 5 +
  v 0 2 3 * v 0 1 2 * v 3 4 6 * v 4 5 6 +
  v 0 1 3 * v 1 2 3 * v 3 5 6 * v 3 4 5 +
  v 0 1 3 * v 1 2 3 * v 3 4 6 * v 4 5 6

/-- The correction cochain on each standard simplex. -/
def twoPrimitive {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2) (β : ⦋5⦌ ⟶ m) :
    ZMod 2 := twoCorrection (triVal c β)

end HigherToposTheory.WielandTower
