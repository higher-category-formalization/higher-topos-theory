module

public import HigherToposTheory.Chapter7.WielandPermutationElem

/-!
# Permutations of homogeneous fourfold tensors

We group the four entries into two ordered pairs. A permutation moves
the entry in slot `i` to slot `g i`, so the new entry in each slot is
read using the inverse permutation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped TensorProduct

namespace HigherToposTheory.WielandTower.FourOp.Permutation

open Swap Exchange

noncomputable section

variable {X : Target}

/-- The homogeneous tensor with the pairing used by the four-output operations. -/
def quad (x : Fin 4 → Elem X) : Elem (Four X) :=
  pair (pair (x 0) (x 1)) (pair (x 2) (x 3))

/-- A chain map realizes a permutation if it moves the slots of every pure tensor. -/
def Does (g : Exchange.S) (f : Four X ⟶ Four X) : Prop :=
  ∀ x : Fin 4 → Elem X, push f (quad x) = quad (fun i => x (g⁻¹ i))

/-- To realize `g * h`, first apply the map for `h`, then the map for `g`. -/
lemma compose {g h : Exchange.S} {u v : Four X ⟶ Four X}
    (hu : Does g u) (hv : Does h v) : Does (g * h) (v ≫ u) := by
  intro x
  rw [comp, hv, hu, mul_inv_rev]
  rfl

end

end HigherToposTheory.WielandTower.FourOp.Permutation
