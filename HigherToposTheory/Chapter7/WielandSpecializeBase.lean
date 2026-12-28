module

public import HigherToposTheory.Chapter7.WielandPermutationAction

/-!
# Shuffle prescriptions for natural four-output operations

The two terms of the shuffle boundary use the fixed permutations of
the four outputs. Only the values and their compatibility are prescribed.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Exchange

/-- Values on the alternating shuffles, extended by zero beyond their support. -/
structure Prescription where
  D : (n : ℕ) → ℕ → (R ⟶ complex.X n)
  support : ∀ n p, n < p → D n p = 0
  boundary : ∀ n p, p ≤ n+1 → D (n+1) p ≫ complex.d (n+1) n =
    (if p = 0 then 0 else D n (p-1) ≫ (rho a).f n + D n (p-1)) +
    (D n p ≫ (rho b).f n + D n p)

end HigherToposTheory.WielandTower.FourOp.Specialize
