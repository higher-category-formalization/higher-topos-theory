module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Vanishing of cup products on pointed representatives

For the generated classes in HTT Warning 7.2.2.31, the Alexander–Whitney
formula gives strict zero identities even when a factor has degree zero.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {p q : ℕ}

private lemma cup_eval (f : X ⟶ EM p) (g : X ⟶ EM q) {m : SimplexCategoryᵒᵖ}
    (x : X.obj m) (β : ⦋p + q⦌ ⟶ m.unop) :
    ((cupKCocycles f g).app m x).1.1 β =
      (f.app m x).1.1 (frontFace p q ≫ β) * (g.app m x).1.1 (backFace p q ≫ β) :=
  cupKFun_zero_eq_awCup (f.app m x).1.1 (g.app m x).1.1 β

/-- The zero cocycle annihilates a cup product on the left. -/
theorem cup_zero_left (p : ℕ) (g : X ⟶ EM q) :
    cupKCocycles (emZero p) g = emZero (p + q) := by
  ext m x
  apply Subtype.ext
  apply Subtype.ext
  funext β
  exact (cup_eval (emZero p) g x β).trans (zero_mul _)

/-- The zero cocycle annihilates a cup product on the right. -/
theorem cup_zero_right (f : X ⟶ EM p) (q : ℕ) :
    cupKCocycles f (emZero q) = emZero (p + q) := by
  ext m x
  apply Subtype.ext
  apply Subtype.ext
  funext β
  exact (cup_eval f (emZero q) x β).trans (mul_zero _)

/-- The cup product of pointed representatives is pointed. -/
theorem cup_point (x : X _⦋0⦌) (f : X ⟶ EM p) (g : X ⟶ EM q)
    (hf : f.app _ x = zeroVertex (ZMod 2) p) (hg : g.app _ x = zeroVertex (ZMod 2) q) :
    (cupKCocycles f g).app _ x = zeroVertex (ZMod 2) (p + q) := by
  apply Subtype.ext
  apply Subtype.ext
  funext β
  rw [cup_eval, hf, hg]
  exact zero_mul (0 : ZMod 2)

end HigherToposTheory.WielandTower
