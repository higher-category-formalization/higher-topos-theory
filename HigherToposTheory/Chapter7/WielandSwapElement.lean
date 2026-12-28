module

public import HigherToposTheory.Chapter7.WielandSwapBase

@[expose] public section

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace HigherToposTheory.WielandTower.FourOp.Swap

/-- The chain interchange sends a homogeneous pure tensor to the reversed tensor
in the summand of opposite bidegree. -/
theorem braid_tmul (A B : Target) {i j n : ℕ} (h : i + j = n) (a : A.X i) (b : B.X j) :
    (braid A B).f n (ιTensorObj A B i j n h (a ⊗ₜ[ZMod 2] b)) =
      ιTensorObj B A j i n ((Nat.add_comm j i).trans h) (b ⊗ₜ[ZMod 2] a) := by
  exact ConcreteCategory.congr_hom (onPair A B i j n h) (a ⊗ₜ[ZMod 2] b)

end HigherToposTheory.WielandTower.FourOp.Swap
