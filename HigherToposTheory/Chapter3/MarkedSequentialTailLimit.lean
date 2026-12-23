module

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Adjunction.Opposites

public section

open CategoryTheory Limits Opposite

namespace HigherToposTheory

noncomputable section

/-- Dropping the first object of a countable inverse tower. -/
def sequentialTail : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone (fun n : ℕ ↦ n + 1) from fun _ _ h ↦ Nat.add_le_add_right h 1).functor.op

private def sequentialPredecessor : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone (fun n : ℕ ↦ n - 1) from fun _ _ h ↦ Nat.sub_le_sub_right h 1).functor.op

private def sequentialTailAdjunction : sequentialTail ⊣ sequentialPredecessor :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun x y ↦ {
      toFun := fun f ↦ (homOfLE (show y.unop - 1 ≤ x.unop from by
        have h : y.unop ≤ x.unop + 1 := leOfHom f.unop
        omega)).op
      invFun := fun f ↦ (homOfLE (show y.unop ≤ x.unop + 1 from by
        have h : y.unop - 1 ≤ x.unop := leOfHom f.unop
        omega)).op
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
    homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
    homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

/-- The original sequential tail functor is initial for limits. -/
instance sequentialTail_initial : sequentialTail.Initial := Functor.initial_of_adjunction sequentialTailAdjunction

/-- The original inverse tower and its tail have canonically isomorphic
limits. -/
def sequentialTailLimitIso {C : Type*} [Category C] (F : ℕᵒᵖ ⥤ C) [HasLimit F] :
    limit F ≅ limit (sequentialTail ⋙ F) :=
  (Functor.Initial.limitIso sequentialTail F).symm

end
end HigherToposTheory
