module

public import HigherToposTheory.Chapter7.WielandMatrixAction

/-!
# Reading a cochain on arbitrary free vectors

For the matrix action in HTT Warning 7.2.2.31, coefficients above the shift
determine the cochain on every generator. The target grades at or below the
shift are trivial. Free extension then gives the values on all matrix entries.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι : Type} {d : ι → ℕ} {t : ℕ}

/-- Extending the coefficients read from a cochain recovers its value on every vector. -/
theorem Reads.tuple_map {a : PositiveTuple (fun i => d i - t)}
    {b : (freeOn d).Hom (positivePolynomialTensor (single t))}
    (h : Reads d t a b) (k : ℕ) (v : (freeOn d).grade k) :
    (tupleHomEquiv d t a).map k v = b.map k v := by
  refine free_ext d _ _ _ ?_ k v
  intro i
  by_cases hi : t < d i
  · apply (shiftedPolynomialEquiv t (d i) hi).injective
    rw [tupleHomEquiv_gen, shiftCoordinate_eval, h i hi]
  · exact (shiftedPolynomial_trivial t (d i) (Nat.le_of_not_lt hi)).elim _ _

/-- Reindexing the loop tuple preserves the coefficients at the increased shift. -/
theorem Reads.loop_map {a : LoopTuple d t}
    {b : (freeOn d).Hom (positivePolynomialTensor (single (t + 1)))}
    (h : Reads d (t + 1) a b) (k : ℕ) (v : (freeOn d).grade k) :
    (tupleHomEquiv d (t + 1) (loopShift d t a)).map k v = b.map k v :=
  Reads.tuple_map (a := loopShift d t a) h k v

end HigherToposTheory.WielandTower
