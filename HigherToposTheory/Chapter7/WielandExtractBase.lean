module

public import HigherToposTheory.Chapter7.WielandTriSum

/-!
# Reflected triangular sums

The coefficient of a fixed entry is computed after reversing the first
row index. A power of two larger than all relevant indices lets a finite
binomial expansion implement division by a power of one plus the variable.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

/-- The coefficient of entry s in row j. -/
def cell (j s : ℕ) : ZMod 2 := if s ≤ j then s.choose (j-s) else 0

/-- The coefficient of entry s after taking a binomial combination of rows. -/
def coeff (w m : ℕ) (f : ℕ → ℕ) (s : ℕ) : ZMod 2 :=
  ∑ r ∈ Finset.range (m+1), (w.choose r : ZMod 2) * cell (f r) s

/-- The symmetry in output degree n+b+a used for the left index a. -/
def Symmetric {G : Type} [AddCommGroup G] [Module (ZMod 2) G]
    (T : ℕ → G) (a b n : ℕ) : Prop :=
  ∀ j ≤ n-b, triSum T j = triSum T (2*n+(n-b)-a-j)

/-- The entry with inner square index n-s, extended by zero. -/
def entry (M : SquareAction) (a b n : ℕ) (x : M.grade n) (s : ℕ) : M.grade (n+b+a) :=
  if h : s ≤ n ∧ n-s ≤ b+a then
    M.composite (b+a-(n-s)) (n-s) n (n+b+a) (by omega) x
  else 0

end HigherToposTheory.WielandTower.Extract
