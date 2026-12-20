module

import HigherToposTheory

/-! Check properness and its square criteria through the Book root. -/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

universe v u

example (C : Type u) [Category.{v} C] [ModelCategory C] (h : IsLeftProper C)
    {A B A' B' : C} {i : A ⟶ B} {j : A ⟶ A'} {j' : B ⟶ B'} {i' : A' ⟶ B'}
    (sq : IsPushout i j j' i') (hi : Cofibration i) (hj : WeakEquivalence j) :
    WeakEquivalence j' ∧ WeakEquivalence j'.op := by
  have hOp : IsRightProper Cᵒᵖ := (isRightProper_op_iff C).2 h
  rw [isLeftProper_iff] at h
  rw [isRightProper_iff] at hOp
  exact ⟨h sq hi hj, hOp sq.op ((fibration_op_iff i).2 hi) ((weakEquivalences_op_iff j).2 hj)⟩

example : List Lean.Name := [``isLeftProper_op_iff, ``isLeftProper_of_all_cofibrant]
