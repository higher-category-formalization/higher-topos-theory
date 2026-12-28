module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The two square indices and the cup index for a mixed term of degree `N + 1`. -/
structure MixPair (n N : ℕ) where
  i : ℕ
  j : ℕ
  k : ℕ
  balance : n + i + (n + j) = N + 1 + k

variable {X : SSet.{0}} {n N : ℕ}

/-- The sum of the two orders of the mixed cup product on a simplex. -/
noncomputable def mixPairValue (u : MixPair n N) {m : SimplexCategory}
    (c : (⦋n⦌ ⟶ m) → ZMod 2) : (⦋N + 1⦌ ⟶ m) → ZMod 2 :=
  cupKFun (N := N + 1) (k := u.k) u.balance (steenrodSqFun u.i n c) (steenrodSqFun u.j n c) +
  cupKFun (N := N + 1) (k := u.k) ((Nat.add_comm _ _).trans u.balance)
    (steenrodSqFun u.j n c) (steenrodSqFun u.i n c)

end HigherToposTheory.WielandTower
