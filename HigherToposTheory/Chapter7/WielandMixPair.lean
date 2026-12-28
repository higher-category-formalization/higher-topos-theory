module

public import HigherToposTheory.Chapter7.WielandMixPrimitive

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

/-- A normalized primitive for the mixed pair obtained by squaring `f` in both indices. -/
noncomputable def mixPairCorrection (f : X ⟶ EM n) (u : MixPair n N) :
    X ⟶ cochains (ZMod 2) N :=
  mixPrimitive u.balance (f ≫ steenrodSq u.i n) (f ≫ steenrodSq u.j n)

/-- Both orders of the mixed product occur in the boundary of the correction. -/
theorem mixPairCorrection_cobdry (f : X ⟶ EM n) (u : MixPair n N)
    {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    cobdry ((mixPairCorrection f u).app m x).1 = mixPairValue u (f.app m x).1.1 :=
  mixPrimitive_squares f u.balance x

end HigherToposTheory.WielandTower
