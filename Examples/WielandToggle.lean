module

import HigherToposTheory.Chapter7.WielandToggleCuts

/-!
# Two independent flips on the identity triangle

The outer degree is two so both inner cuts see the whole triangle.
Start with degree and bit (1, 1) on the left and (0, 0) on the right.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

-- The first coordinate flips both bits. The second exchanges the two blocks.
private def leftInput (v : Walk.V) : ℕ × ZMod 2 :=
  if v.2 = 0 then (1, 1 + v.1) else (0, v.1)

-- Even the left degree and bit alone distinguish all four input configurations.
example : Function.Injective leftInput := by
  intro v w
  decide +revert

private noncomputable def triangleCut (v : Walk.V) : (T ⦋2⦌).X 5 :=
  let l := leftInput v
  let r := leftInput (v + (0, 1))
  fourCut 2 l.1 r.1 (n := 3) (by dsimp [l, r]; decide +revert)
    v.2 l.2 r.2 (𝟙 ⦋2⦌)

private theorem triangleSteps (v : Walk.V) :
    (output a ⦋2⦌).f (3 + 2) (triangleCut v) = triangleCut (v + (1, 0)) ∧
    (output b ⦋2⦌).f (3 + 2) (triangleCut v) = triangleCut (v + (0, 1)) := by
  dsimp only [triangleCut]
  rw [four_a, four_b]
  have cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨x, y⟩ := v
  rcases cases x with rfl | rfl <;> rcases cases y with rfl | rfl <;>
    exact ⟨rfl, rfl⟩

-- Check the full translation action, including the product of the two flips.
example (u v : Walk.V) :
    (output (embed u) ⦋2⦌).f (3 + 2) (triangleCut v) = triangleCut (v + u) := by
  have cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨x, y⟩ := u
  rcases cases x with rfl | rfl <;> rcases cases y with rfl | rfl <;>
    simp only [embed, ↓reduceIte, one_ne_zero, one_mul, mul_one]
  · rw [oneOut, show ((0, 0) : Walk.V) = 0 from rfl, add_zero]
    rfl
  · exact (triangleSteps v).2
  · exact (triangleSteps v).1
  · rw [mulOut]
    change (output a ⦋2⦌).f (3 + 2) ((output b ⦋2⦌).f (3 + 2) (triangleCut v)) = _
    rw [(triangleSteps v).2, (triangleSteps _).1, add_assoc]
    rfl

end HigherToposTheory.WielandTower.FourOp.Specialize
