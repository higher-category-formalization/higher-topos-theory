module

import HigherToposTheory.Chapter7.WielandFreeModule
import HigherToposTheory.Chapter7.WielandPolynomialSquares

/-!
# Two free unstable generators in every degree

For the free modules used in the approach to HTT Warning 7.2.2.31, send one
generator in degree `n` to `tⁿ` and the other to zero. The same map detects
the top square of the first generator, including in degree zero.
-/

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

local notation "deg" => (Prod.fst : ℕ × Bool → ℕ)

private def values (p : ℕ × Bool) : polynomialModule.grade (deg p) :=
  if p.2 then monomial p.1 else 0

private noncomputable def detect : (freeOn deg).Hom polynomialModule :=
  freeLift deg polynomialModule values

private theorem detect_true (n : ℕ) :
    detect.map n (freeGen deg (n, true)) = monomial n :=
  freeLift_gen deg polynomialModule values (n, true)

example (n : ℕ) : freeGen deg (n, true) ≠ freeGen deg (n, false) := by
  have hzero : detect.map n (freeGen deg (n, false)) = 0 :=
    freeLift_gen deg polynomialModule values (n, false)
  intro h
  have e := detect_true n
  rw [h, hzero] at e
  exact zero_ne_one (α := ZMod 2) e

private theorem detect_top (n : ℕ) :
    detect.map (n + n) ((freeOn deg).sq n n (freeGen deg (n, true))) =
      monomial (n + n) := by
  rw [detect.comm_sq, detect_true]
  change polynomial.sq n n _ = _
  rw [sq_monomial, Nat.choose_self, Nat.cast_one, one_smul]

private theorem top_ne_zero (n : ℕ) :
    (freeOn deg).sq n n (freeGen deg (n, true)) ≠ 0 := by
  intro h
  have e := detect_top n
  rw [h, map_zero] at e
  exact zero_ne_one (α := ZMod 2) e

example (i : ℕ) (hi : 0 < i) :
    freeGen deg (0, true) ≠ 0 ∧
    (freeOn deg).sq 0 0 (freeGen deg (0, true)) = freeGen deg (0, true) ∧
    (freeOn deg).sq i 0 (freeGen deg (0, true)) = 0 := by
  have h := (freeOn deg).sq_zero 0 (freeGen deg (0, true))
  refine ⟨?_, h, (freeOn deg).unstable hi _⟩
  exact h ▸ top_ne_zero 0

end HigherToposTheory.WielandUnstableSquares.TensorResolution
