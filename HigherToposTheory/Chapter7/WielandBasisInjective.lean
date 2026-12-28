module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# Recovering the horizontal steps of a shuffle word
-/

public section

namespace HigherToposTheory.WielandTower.ShuffleBasis
open Exchange CategoryTheory CategoryTheory.Limits SSet

/-- A word determines its shuffle since consecutive vertices determine each step. -/
theorem word_injective (n : ℕ) : Function.Injective (word (n := n)) := by
  intro A B h
  have vertices (j : Fin (n + 1)) : Walk.path A 0 j = Walk.path B 0 j :=
    embed_injective (congrFun h j)
  ext i
  have steps := vertices i.succ
  rw [Walk.path_succ, Walk.path_succ, vertices i.castSucc, add_right_inj] at steps
  by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;> simp [Walk.step, hi, hj] at steps ⊢

end HigherToposTheory.WielandTower.ShuffleBasis
