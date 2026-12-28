module

public import HigherToposTheory.Chapter7.WielandPermutationExt
public import HigherToposTheory.Chapter7.WielandPermutationClosure

/-!
# Three permutations of the four outputs

The two double transpositions recover the swaps within and between the
pairs. The transposition used in the shuffle exchange crosses the middle
two factors. In each case it suffices to recognize the map on homogeneous
fourfold tensors.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Permutation

open Swap Exchange

variable (X : Target)

/-- The permutation (01)(23) swaps both pairs internally. -/
theorem horizontal : perm X Exchange.a = braid X X ⊗ₘ braid X X := by
  apply Does.unique (spec Exchange.a)
  intro x
  unfold quad
  rw [mapPair, flipPair, flipPair]
  rfl

/-- The permutation (02)(13) exchanges the two pairs. -/
theorem vertical : perm X b = braid (X ⊗ X) (X ⊗ X) := by
  apply Does.unique (spec b)
  intro x
  unfold quad
  rw [flipPair]
  rfl

/-- The permutation (12) exchanges the middle factors across the pairing. -/
theorem diagonal : perm X t = middle X := by
  apply Does.unique (spec t)
  intro x
  exact middlePair (x 0) (x 1) (x 2) (x 3)

end HigherToposTheory.WielandTower.FourOp.Permutation
