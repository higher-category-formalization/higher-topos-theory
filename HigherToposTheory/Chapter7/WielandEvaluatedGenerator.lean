module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandRealizeGenerator
public import HigherToposTheory.Chapter7.WielandTruncatedOperation

/-!
# Realizing generators on a pointed family

For HTT Warning 7.2.2.31, use the coordinate projection whenever the
generator survives the shift. Below the shift the projection may still
detect components, so we choose the zero map on the entire product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι : Type} (x : X _⦋0⦌) (d : ι → ℕ) (t : ℕ)
    (p : X ⟶ gem (fun i => d i - t)) (hp : p.app _ x = gemPoint _)
    (A : PointEvaluation x d t)

/-- Below the shift there is no pointed value to check. -/
theorem realizesAt_low (k : ℕ) (v : (freeOn d).grade k) (hk : k < t) :
    RealizesAt x d t p hp A k v (emZero (k - t)) where
  toRealizes := realizes_low d t k v hk
  low _ := rfl
  value h := (Nat.not_le_of_lt hk h).elim

variable {x d t p hp A}

/-- A family reading the generators supplies the generator case of free induction. -/
theorem ReadsPoint.realizesAt_gen (h : ReadsPoint x d t p hp A) (i : ι) :
    ∃ q, RealizesAt x d t p hp A (d i) (freeGen d i) q := by
  rcases lt_or_ge (d i) t with hi | hi
  · exact ⟨_, realizesAt_low x d t p hp A (d i) (freeGen d i) hi⟩
  · exact ⟨_, realizes_gen d t i, fun hl => (Nat.not_lt_of_ge hi hl).elim, h i⟩

end HigherToposTheory.WielandTower
