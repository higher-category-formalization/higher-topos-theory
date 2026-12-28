module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# Alternating shuffle words are based and reduced
-/

public section

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange CategoryTheory CategoryTheory.Limits SSet

variable {n : ℕ}

/-- Every shuffle starts at the identity permutation. -/
theorem word_zero (A : Finset (Fin n)) : word A 0 = 1 := by
  rw [word, Function.comp_apply, Walk.path_zero, embed_zero]

/-- Each horizontal or vertical step changes the permutation of the corners. -/
theorem word_reduced (A : Finset (Fin n)) : Reduced (word A) := by
  intro i h
  have heq := embed_injective h
  rw [Walk.path_succ] at heq
  have hz : Walk.step A i = 0 := add_left_cancel (heq.symm.trans (add_zero _).symm)
  unfold Walk.step at hz
  split at hz <;> simp at hz

end HigherToposTheory.WielandTower.ShuffleBasis
