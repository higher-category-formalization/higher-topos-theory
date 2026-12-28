module

public import HigherToposTheory.Chapter7.WielandFirstSquareClasses

/-!
# Unary suspension one degree above the generator

For HTT Warning 7.2.2.31, suspension carries the two possible classes,
zero and the first square, to distinct classes that exhaust the target.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Suspension is bijective one degree above every positive generator. -/
theorem unary_first_bijective {n : ℕ} (hn : 0 < n) :
    Function.Bijective (unarySuspension n (n + 1)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro a ha
    rcases unary_first_classes (Nat.succ_pos n) a with h | h
    · exact h
    rw [h, unary_first_suspends] at ha
    exact (unary_first_nonzero hn ha).elim
  · intro b
    rcases unary_first_classes hn b with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨unaryFirstSquare (n + 1), unary_first_suspends n⟩

end HigherToposTheory.WielandTower
