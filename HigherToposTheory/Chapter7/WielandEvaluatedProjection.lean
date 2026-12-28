module

public import HigherToposTheory.Chapter7.WielandEvaluatedGenerator

/-!
# Specifying the generator map for pointed evaluation

For HTT Warning 7.2.2.31, the pointed and double-loop tests must use the
same representative. Keep the projection at and above the shift and use
the zero map below it, even on disconnected products.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι : Type} {x : X _⦋0⦌} {d : ι → ℕ} {t : ℕ}
    {p : X ⟶ gem (fun i => d i - t)} {hp : p.app _ x = gemPoint _}
    {A : PointEvaluation x d t}

/-- A surviving generator is realized by its coordinate projection. -/
theorem ReadsPoint.realizesAt_projection (h : ReadsPoint x d t p hp A) (i : ι) (hi : t ≤ d i) :
    RealizesAt x d t p hp A (d i) (freeGen d i) (gemProjection (fun j => d j - t) i) where
  toRealizes := realizes_gen d t i
  low hl := (Nat.not_lt_of_ge hi hl).elim
  value := h i

/-- Specify the map in both branches so further tests can use the same generator case. -/
theorem ReadsPoint.realizesAt_gen_map (h : ReadsPoint x d t p hp A) (i : ι) :
    RealizesAt x d t p hp A (d i) (freeGen d i)
      (if t ≤ d i then gemProjection (fun j => d j - t) i else emZero (d i - t)) := by
  split
  · rename_i hi
    exact h.realizesAt_projection i hi
  · rename_i hi
    exact realizesAt_low x d t p hp A (d i) (freeGen d i) (Nat.lt_of_not_ge hi)

end HigherToposTheory.WielandTower
