module

public import HigherToposTheory.Chapter7.WielandPointAction

/-!
# Sums and squares of a single pointed class

For the single-coordinate projection in the Wieland tower (HTT Warning 7.2.2.31),
consider classes that are zero or equal to the pulled-back generator in its original degree.
The following lemmas propagate this alternative through sums and squares.
-/

@[expose] public noncomputable section

open SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}}

/-- Two copies of the same transported class cancel in mod-two cohomology. -/
theorem unary_add (x : X _⦋0⦌) {n k : ℕ} (u : PointH x n) (a b : PointH x k)
    (ha : a = 0 ∨ ∃ h : n = k, a = cast (congrArg (PointH x) h) u)
    (hb : b = 0 ∨ ∃ h : n = k, b = cast (congrArg (PointH x) h) u) :
    a + b = 0 ∨ ∃ h : n = k, a + b = cast (congrArg (PointH x) h) u := by
  rcases ha with rfl | ⟨h, rfl⟩
  · rwa [zero_add]
  rcases hb with rfl | ⟨_, rfl⟩
  · rw [add_zero]
    exact Or.inr ⟨h, rfl⟩
  exact Or.inl (neg_add_cancel (cast (congrArg (PointH x) h) u))

/-- If positive squares kill the generator, only the zeroth square can preserve it. -/
theorem unary_square (x : X _⦋0⦌) {n k : ℕ} (u : PointH x n)
    (hu : ∀ j, 0 < j → pointSqLinear x j n u = 0) (a : PointH x k)
    (ha : a = 0 ∨ ∃ h : n = k, a = cast (congrArg (PointH x) h) u) (i : ℕ) :
    pointSqLinear x i k a = 0 ∨
      ∃ h : n = k + i, pointSqLinear x i k a = cast (congrArg (PointH x) h) u := by
  rcases ha with rfl | ⟨h, ha⟩
  · exact Or.inl (map_zero _)
  subst k
  rw [ha]
  cases i with
  | zero => exact Or.inr ⟨rfl, (pointedSquares x).sq_zero _ u⟩
  | succ j => exact Or.inl (hu _ (Nat.succ_pos j))

end HigherToposTheory.WielandTower
