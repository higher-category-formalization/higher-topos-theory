module

public import HigherToposTheory.Chapter7.WielandPermutationElem
public import HigherToposTheory.Chapter7.WielandSwapElement

/-!
# Interchange and tensor maps on homogeneous pairs

These formulas let us compute the middle transposition by acting on the
inner pair, even when its two entries have different degrees.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet HomologicalComplex
open scoped TensorProduct

namespace HigherToposTheory.WielandTower.FourOp.Permutation

open Swap

variable {A B C D : Target}

/-- Interchanging the factors reverses a homogeneous pair. -/
lemma flipPair (x : Elem A) (y : Elem B) :
    push (braid A B) (pair x y) = pair y x := by
  have reindex (n : ℕ) (h : y.1 + x.1 = n) :
      (⟨n, ιTensorObj B A y.1 x.1 n h (y.2 ⊗ₜ[ZMod 2] x.2)⟩ : Elem (B ⊗ A)) = pair y x := by
    subst n
    rfl
  dsimp only [push, pair]
  rw [braid_tmul]
  exact reindex _ (Nat.add_comm y.1 x.1)

/-- The tensor of two chain maps acts on each entry of a homogeneous pair. -/
lemma mapPair (f : A ⟶ C) (g : B ⟶ D) (x : Elem A) (y : Elem B) :
    push (f ⊗ₘ g) (pair x y) = pair (push f x) (push g y) := by
  have e := ConcreteCategory.congr_hom (ι_mapBifunctorMap f g F c x.1 y.1 (x.1 + y.1) rfl)
    (x.2 ⊗ₜ[ZMod 2] y.2)
  exact congrArg (Sigma.mk (β := fun i => ((C ⊗ D).X i : Type)) (x.1 + y.1)) e

end HigherToposTheory.WielandTower.FourOp.Permutation
