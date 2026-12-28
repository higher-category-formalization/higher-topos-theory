module

public import HigherToposTheory.Chapter7.WielandSwapOperations
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Homogeneous elements of the fourfold tensor product

Recording the degree with each element lets us compare pure tensors before
and after permuting factors, even when their degrees occur in a different order.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CategoryTheory.Limits SSet HomologicalComplex
open scoped TensorProduct

namespace HigherToposTheory.WielandTower.FourOp.Permutation

noncomputable section

/-- A homogeneous element of a chain complex together with its degree. -/
abbrev Elem (A : Target) := Σ i : ℕ, (A.X i : Type)

variable {A B C : Target}

/-- Include a pure tensor in the summand indexed by the two input degrees. -/
def pair (x : Elem A) (y : Elem B) : Elem (A ⊗ B) :=
  ⟨x.1 + y.1, ιTensorObj A B x.1 y.1 _ rfl (x.2 ⊗ₜ[ZMod 2] y.2)⟩

/-- Apply a chain map in the degree of a homogeneous element. -/
def push (f : A ⟶ B) (x : Elem A) : Elem B := ⟨x.1, f.f x.1 x.2⟩

lemma comp (f : A ⟶ B) (g : B ⟶ C) (x : Elem A) :
    push (f ≫ g) x = push g (push f x) := rfl

/-- The parenthesization used for the four outputs of a natural operation. -/
abbrev Four (X : Target) := (X ⊗ X) ⊗ (X ⊗ X)

lemma pushId (x : Elem A) : push (𝟙 A) x = x := rfl

end

end HigherToposTheory.WielandTower.FourOp.Permutation
