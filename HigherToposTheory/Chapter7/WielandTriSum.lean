module

public import HigherToposTheory.Chapter7.WielandUniversalAdem

/-!
# Symmetric binomial sums for the left index two

For a class of degree `n`, the inner square of index `n - s` uses cup
index `s`. The outer index is fixed by the total increase `b + 2`.
We set terms with either square index negative to zero.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- The triangular sum with coefficient one on its last entry. -/
def triSum (T : ℕ → G) (j : ℕ) : G :=
  ∑ s ∈ Finset.range (j + 1), (s.choose (j - s) : ZMod 2) • T s

/-- The nested operation with inner cup index `s`, in a fixed output degree. -/
def triEntry (M : SquareAction) (b n : ℕ) (x : M.grade n) (s : ℕ) : M.grade (n + b + 2) :=
  if h : s ≤ n ∧ n - s ≤ b + 2 then
    M.composite (b + 2 - (n - s)) (n - s) n (n + b + 2) (by omega) x
  else 0

/-- The comparisons needed for the left index two, where `m = n - b`. -/
def TriSymmetry (T : ℕ → G) (n m : ℕ) : Prop :=
  ∀ j ≤ m, triSum T j = triSum T (2 * n - 2 + m - j)

end HigherToposTheory.WielandTower
