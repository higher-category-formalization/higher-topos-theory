module

public import HigherToposTheory.Chapter7.WielandDoubleValue
public import HigherToposTheory.Chapter7.WielandReadLoop

/-!
# Reading double-loop coefficients on homogeneous vectors

Shifting both tuples once lets the loop comparison handle all degrees,
including those where truncation forces the coefficient to vanish.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι κ : Type}

/-- Evaluating the columns on a double loop gives the tuple read from the same cochain. -/
theorem doubleValue_eq_of_readsOn (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (v : ∀ j, (freeOn d).grade (e j)) (a : DoubleTuple d t)
    (b : (freeOn d).Hom (positivePolynomialTensor (single (t + 1 + 1))))
    (c : PositiveTuple (fun j => e j - t - 1 - 1))
    (ha : Reads d (t + 1 + 1) a b) (hc : ReadsOn d e (t + 1 + 1) v c b) :
    (fun j => doubleValue d t (e j) (v j) a) = c := by
  have h := loopValue_eq_of_readsOn d e (t + 1) v (doubleShift d t a) b (doubleShift e t c) ha hc
  funext j
  exact Subtype.ext (congrArg Subtype.val (congrFun h j))

end HigherToposTheory.WielandTower
