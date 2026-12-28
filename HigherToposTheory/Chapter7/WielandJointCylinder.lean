module

public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Holding the base map fixed in the Wieland tower

For HTT Warning 7.2.2.31, a nullhomotopy of the attachment on the next
fiber changes the joint map only in its second coordinate.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- Pair a relative cylinder with a map that stays fixed throughout the cylinder. -/
theorem joint_cylinder {X W Y : SSet.{0}} {w : W _⦋0⦌}
    (u : W ⟶ X) (a b : W ⟶ Y) (h : RelCylinder (.ofSimplex w) a b) :
    RelCylinder (.ofSimplex w) (lift u a) (lift u b) := by
  obtain ⟨H, h₀, h₁, hw⟩ := h
  exact ⟨lift (fst _ _ ≫ u) H, by simp [h₀], by simp [h₁], by rw [comp_lift, hw]; simp⟩

end HigherToposTheory.WielandTower
