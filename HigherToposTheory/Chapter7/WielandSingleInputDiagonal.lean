module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Detecting simplices of an Eilenberg–Mac Lane space in its defining degree
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleInput

/-- A normalized cocycle on the standard simplex in its own degree is determined
by its value on the identity simplex, including in degree zero. -/
theorem diagonal_injective (n : ℕ) :
    Function.Injective (fun x : (EM n) _⦋n⦌ => x.1.1 (𝟙 ⦋n⦌)) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext α
  by_cases hα : Mono α
  · rw [SimplexCategory.eq_id_of_mono α]
    exact h
  · exact (x.1.2 α hα).trans (y.1.2 α hα).symm

end HigherToposTheory.WielandTower.SingleInput
