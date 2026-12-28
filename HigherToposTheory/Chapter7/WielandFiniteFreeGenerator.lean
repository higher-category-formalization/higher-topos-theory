module

public import HigherToposTheory.Chapter7.WielandFreeGenerator

/-!
# Finite grades of the free unstable module on one generator

For the resolution used in the Sullivan argument for HTT Warning 7.2.2.31,
only generators of degree at most `k` can contribute to grade `k`.
-/

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- A grade consists of symmetric coefficients on a finite level of tuples. -/
public theorem freeOne_finite (n k : ℕ) : Finite ((freeOne n).grade k) :=
  inferInstanceAs (Finite (symmetricTests n k))

/-- A generator above degree `k` contributes only zero in that degree. -/
public theorem freeOne_above (n k : ℕ) (h : k < n) : Subsingleton ((freeOne n).grade k) := by
  have : IsEmpty (Level n k) := by
    refine ⟨fun v => h.not_ge ?_⟩
    calc
      n = mass (0 : Fin n → ℕ) := by simp [mass]
      _ ≤ mass v.val := mass_mono (fun i => Nat.zero_le _)
      _ = k := v.property
  exact inferInstanceAs (Subsingleton (symmetricTests n k))

end HigherToposTheory.WielandUnstableSquares.TensorResolution
