module

import HigherToposTheory.Chapter6.WithInitialCospanSquare

/-! The identity square in the square poset distinguishes the two cospan legs. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.SimplicialObjectRestriction (FaceCospan)
open scoped Simplicial

private noncomputable def cospanLeg (j : WalkingCospan) : (nerve SquarePoset.{0}) _⦋0⦌ :=
  (nerveMap withInitialCospanToSquare.{0}).app (op ⦋0⦌)
    (nerveVertex (WithInitial.of (AsSmall.up.obj j : FaceCospan.{0})))

example : (cospanLeg WalkingCospan.left).obj 0 = ⟨(1, 0)⟩ ∧
    (cospanLeg WalkingCospan.right).obj 0 = ⟨(0, 1)⟩ := ⟨rfl, rfl⟩

example : cospanLeg WalkingCospan.left ≠ cospanLeg WalkingCospan.right := by
  intro h
  have h₁ : (1 : Fin 2) = 0 := congrArg (fun z ↦ (z.obj 0).down.1) h
  exact (by decide : (1 : Fin 2) ≠ 0) h₁
