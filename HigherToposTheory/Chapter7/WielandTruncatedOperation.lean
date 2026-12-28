module

public import HigherToposTheory.Chapter7.WielandRealizeZero
public import HigherToposTheory.Chapter7.WielandValueSquare

/-!
# Zero realizations below the shift

For HTT Warning 7.2.2.31, a generator below the shift has a degree-zero
target. Its projection can be nonconstant on a disconnected product.
Choosing the zero map makes the truncation explicit on the whole product
while preserving both cyclic and loop comparisons.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t k : ℕ)

/-- Below the shift both coefficient subtypes force the value to vanish. -/
theorem realizes_low (v : (freeOn d).grade k) (hk : k < t) :
    Realizes d t k v (emZero (k - t)) :=
  realizes_of_zero_values d t k v
    (fun a => (opValue d t k v a).property (Nat.sub_eq_zero_of_le hk.le))
    (fun a => (loopValue d t k v a).property (by omega))

/-- The zero map also realizes every square of a low input, even above the shift. -/
theorem realizes_low_sq (i : ℕ) (v : (freeOn d).grade k) (hk : k < t) :
    Realizes d t (k + i) ((freeOn d).sq i k v) (emZero (k + i - t)) :=
  realizes_of_zero_values d t (k + i) _
    (fun a => opValue_sq_low d t k i v a hk)
    (fun a => loopValue_sq_low d t k i v a hk)

end HigherToposTheory.WielandTower
