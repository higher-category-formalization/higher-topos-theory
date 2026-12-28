module

public import HigherToposTheory.Chapter7.WielandMixPair

@[expose] public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Off-diagonal cup indices in the binomial comparison for HTT Warning 7.2.2.31.
We take only `s < t` because each mixed pair already includes both orders. -/
abbrev MixIndex (p q n : ℕ) :=
  {z : Fin (p + 1) × Fin (p + 1) // z.1.val < z.2.val ∧ z.2.val ≤ n ∧
    p ≤ z.1.val + z.2.val ∧ z.1.val + z.2.val ≤ p + q}

variable {p q n b : ℕ}

/-- The two binomial coefficients have common lower index `s + t - p`. -/
def mixIndexWeight (z : MixIndex p q n) : ZMod 2 :=
  let s := z.val.1.val
  let t := z.val.2.val
  (s.choose (s + t - p) : ZMod 2) * (t.choose (s + t - p) : ZMod 2)

/-- Convert the inner cup indices to square indices and retain the outer cup
index, so the mixed product has degree `n + b + 2`. -/
def mixIndexPair (h : p + q + b + 2 = 3 * n) (z : MixIndex p q n) : MixPair n (n + b + 1) where
  i := n - z.val.1.val
  j := n - z.val.2.val
  k := p + q - (z.val.1.val + z.val.2.val)
  balance := by
    have hz := z.property
    omega

end HigherToposTheory.WielandTower
