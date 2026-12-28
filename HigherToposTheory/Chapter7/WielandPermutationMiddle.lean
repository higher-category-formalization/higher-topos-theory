module

public import HigherToposTheory.Chapter7.WielandPermutationAssoc
public import HigherToposTheory.Chapter7.WielandPermutationFlip

/-!
# Interchanging the middle two tensor factors

The middle adjacent transposition crosses the boundary between the two pairs.
Reassociate to bring the middle factors together, apply the mod-two chain swap,
and restore the original parenthesization.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet
namespace HigherToposTheory.WielandTower.FourOp.Permutation
open Swap Exchange
open scoped TensorProduct
noncomputable section

/-- Swap the second and third factors of the paired fourfold tensor. -/
def middle (X : Target) : Four X ⟶ Four X :=
  (α_ X X (X ⊗ X)).hom ≫
    (𝟙 X ⊗ₘ ((α_ X X X).inv ≫ (braid X X ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom)) ≫
    (α_ X X (X ⊗ X)).inv

/-- On homogeneous tensors the outer entries stay fixed, with no sign in characteristic two. -/
theorem middlePair {A : Target} (x y z w : Elem A) :
    push (middle A) (pair (pair x y) (pair z w)) = pair (pair x z) (pair y w) := by
  unfold middle
  rw [comp, assocPair, comp, mapPair, pushId, comp, unassocPair, comp, mapPair,
    flipPair, pushId, assocPair, unassocPair]

end
end HigherToposTheory.WielandTower.FourOp.Permutation
