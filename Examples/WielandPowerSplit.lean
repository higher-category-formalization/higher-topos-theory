module

import HigherToposTheory.Chapter7.WielandPowerSplit

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

-- For 4t + 6 the split supplies both smaller pairs needed for the two bracketings.
example (t b : ℕ) (hb : 4 * t + 6 < 2 * b) :
    ∃ r s : ℕ, 4 * t + 6 = r + s ∧ r < 4 * t + 6 ∧ s < 4 * t + 6 ∧
      r < 2 * s ∧ s < 2 * b ∧ ((s - 1).choose r : ZMod 2) = 1 := by
  have hn : ¬ ∃ k : ℕ, 4 * t + 6 = 2 ^ k := by
    rintro ⟨_ | _ | k, hk⟩
    · simp at hk
    · simp at hk
    · rw [pow_succ, pow_succ] at hk
      omega
  obtain ⟨r, s, hsum, hr, hle, hc⟩ := power_split (by omega) hn
  exact ⟨r, s, hsum, by omega, by omega, by omega, by omega, hc⟩

-- The lowest set bit gives equality in the bound for 6 and 12, and slack for 10.
example : ∃ r s : ℕ, 6 = r + s ∧ 0 < r ∧ 2 * r = s ∧ ((s - 1).choose r : ZMod 2) = 1 :=
  ⟨2, 4, by decide⟩

example : ∃ r s : ℕ, 10 = r + s ∧ 0 < r ∧ 2 * r < s ∧ ((s - 1).choose r : ZMod 2) = 1 :=
  ⟨2, 8, by decide⟩

example : ∃ r s : ℕ, 12 = r + s ∧ 0 < r ∧ 2 * r = s ∧ ((s - 1).choose r : ZMod 2) = 1 :=
  ⟨4, 8, by decide⟩

-- At 8 both candidates meet the size bound, but both leading coefficients vanish.
example : ¬ ∃ r s : ℕ, 8 = r + s ∧ 0 < r ∧ 2 * r ≤ s ∧ ((s - 1).choose r : ZMod 2) = 1 := by
  rintro ⟨r, s, hsum, hr, hle, hcoeff⟩
  have : r = 1 ∧ s = 7 ∨ r = 2 ∧ s = 6 := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (by decide : ¬ _) hcoeff

-- Zero is not a power of two, but positivity of the first summand rules it out.
example : ¬ ∃ r s : ℕ, 0 = r + s ∧ 0 < r ∧ 2 * r ≤ s ∧ ((s - 1).choose r : ZMod 2) = 1 := by
  rintro ⟨r, s, hsum, hr, _⟩
  omega

end HigherToposTheory.WielandTower
