module

public import Mathlib.Data.Nat.Choose.Lucas

/-!
# A mixed coefficient for the Wieland primitive test

For the argument toward HTT Warning 7.2.2.31, a positive degree other than
a power of two contributes a mixed term to the binomial expansion modulo two.
-/

namespace HigherToposTheory.WielandTower

/-- A positive nonpower of two has an odd interior binomial coefficient. -/
public theorem mixed_odd (k : ℕ) (hk : 0 < k) (hn : ¬ ∃ r : ℕ, k = 2 ^ r) :
    ∃ p : ℕ, 0 < p ∧ p < k ∧ (k.choose p : ZMod 2) = 1 := by
  by_contra h
  refine hn ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hk ?_⟩
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_Icc.mp hp
  rcases Nat.mod_two_eq_zero_or_one (k.choose p) with he | ho
  · exact he
  · apply False.elim (h ⟨p, hp₁, by omega, ?_⟩)
    rw [← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff']
    exact ho

end HigherToposTheory.WielandTower
