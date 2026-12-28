module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic

/-!
# Evaluation on degenerate simplices

For the dimension bound in the finite-input argument of HTT Warning 7.2.2.31,
only nondegenerate simplices can contribute to a normalized cocycle.
-/

public section

open CategoryTheory SSet Simplicial
open HigherToposTheory.SimplicialEilenbergMacLane

namespace HigherToposTheory.WielandTower.FiniteInput

/-- A mod-two cocycle evaluates to zero on every degenerate simplex of its degree. -/
theorem eval_zero {X : SSet.{0}} {n : ℕ} (f : X ⟶ (cocycles (ZMod 2) n : SSet.{0}))
    (x : X _⦋n⦌) (hx : x ∈ X.degenerate n) : (f.app _ x).1.1 (𝟙 ⦋n⦌) = 0 := by
  obtain ⟨m, hm, θ, y, rfl⟩ := hx
  have h := ConcreteCategory.congr_hom (f.naturality θ.op) y
  simp only [ConcreteCategory.comp_apply] at h
  rw [h]
  change (f.app _ y).1.1 (𝟙 ⦋n⦌ ≫ θ) = 0
  rw [Category.id_comp]
  exact (f.app _ y).1.2 θ fun hθ ↦ (Nat.not_le_of_lt hm) (SimplexCategory.le_of_mono θ)

end HigherToposTheory.WielandTower.FiniteInput
