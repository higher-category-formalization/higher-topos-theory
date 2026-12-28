module

public import HigherToposTheory.Chapter7.WielandGridCycleData

/-! # Shuffling a simplex with a vertex -/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.ZeroTest

open GridPath GridCycle

variable {Y : SSet.{0}}

/-- The shuffles with a fixed vertex assemble into a simplicial map. -/
theorem slice (X : SSet.{0}) (v : Y _⦋0⦌) :
    ∃ j : X ⟶ X ⊗ Y, ∀ (p : ℕ) (u : X _⦋p⦌),
      j.app _ u = shuffle (p := p) (q := 0) u v (first p 0) := by
  refine ⟨CartesianMonoidalCategory.lift (𝟙 X) (SSet.const v), ?_⟩
  intro p u
  have hl : left (first p 0) = 𝟙 ⦋p⦌ := (first_faces p 0).1
  have hr : right (first p 0) = ⦋p⦌.const ⦋0⦌ 0 := Subsingleton.elim _ _
  unfold shuffle
  rw [hl, hr]
  refine Prod.ext ?_ rfl
  change u = X.map (𝟙 (Opposite.op ⦋p⦌)) u
  rw [X.map_id]
  rfl

end HigherToposTheory.WielandTower.ZeroTest
