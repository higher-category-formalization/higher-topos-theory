module

public import HigherToposTheory.Chapter7.WielandTwoRemaining

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Given the left-two relations in degrees at least three, the remaining
universal tests reduce to powers of two starting at four. -/
theorem remainingAdem_iff_four_of_two
    (htwo : ∀ b n : ℕ, 2 ≤ b → b ≤ n → 3 ≤ n → UniversalAdem 2 b n) :
    RemainingAdem ↔ ∀ k b n : ℕ, 2 ≤ k → 2 ^ k < 2 * b → 2 ≤ b → b ≤ n → 3 ≤ n →
      UniversalAdem (2 ^ k) b n := by
  rw [remainingAdem_iff_above_two]
  constructor
  · exact fun h k b n hk => h k b n (by omega)
  intro h k b n hk hab hb hbn hn
  rcases hk.eq_or_lt with rfl | hbig
  · exact htwo b n hb hbn hn
  · exact h k b n hbig hab hb hbn hn

end HigherToposTheory.WielandTower
