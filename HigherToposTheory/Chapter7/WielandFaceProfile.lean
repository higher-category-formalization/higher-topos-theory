module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import Mathlib.Data.Fintype.BigOperators

/-!
# Face profiles one degree above a generator

In the unary suspension problem of HTT Warning 7.2.2.31 the faces of
an (n+2)-simplex give a symmetric matrix indexed by omitted vertices.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

variable {n : ℕ}

/-- The values on the ordered facets. -/
def faceProfile (x : (EM n) _⦋n+1⦌) : Fin (n+2) → ZMod 2 :=
  fun i => x.1.1 (SimplexCategory.δ i)

/-- Omit the diagonal entry when reading a face of the next simplex. -/
def deletedRow (G : Fin (n+3) → Fin (n+3) → ZMod 2) (i : Fin (n+3)) :
    Fin (n+2) → ZMod 2 := fun j => G i (i.succAbove j)

/-- Evaluation on a face profile, extended by zero outside the image. -/
def profileEval (f : EM n ⟶ EM (n+1)) (v : Fin (n+2) → ZMod 2) : ZMod 2 := by
  classical
  exact if h : ∃ x, faceProfile (n := n) x = v then emEval f h.choose else 0

end HigherToposTheory.WielandTower
