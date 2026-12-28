module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandAWFaces

/-!
# Transport of the Alexander–Whitney cup product

The first-square Cartan formula compares products whose total degrees
agree by arithmetic. We evaluate the transported product on simplices.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- Transport in the target degree changes only the degree witness of cup-zero. -/
lemma cupCast_eval {X : SSet.{0}} {p q N : ℕ} (h : p + q = N)
    (a : X ⟶ EM p) (b : X ⟶ EM q) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ((cupKCocycles a b ≫ eqToHom (show EM (p + q) = EM N from congrArg EM h)).app m x).1.1 =
      cupKFun (p := p) (q := q) (N := N) (k := 0) h (a.app m x).1.1 (b.app m x).1.1 := by
  subst N
  rfl

open scoped Simplicial

private lemma cupZero_cast {p q N : ℕ} (h : p + q = N) {m : SimplexCategory}
    (a : (⦋p⦌ ⟶ m) → ZMod 2) (b : (⦋q⦌ ⟶ m) → ZMod 2) (β : ⦋N⦌ ⟶ m) :
    cupKFun (p := p) (q := q) (N := N) (k := 0) h a b β =
      a ((frontFace p q ≫ eqToHom (by rw [h])) ≫ β) *
      b ((backFace p q ≫ eqToHom (by rw [h])) ≫ β) := by
  subst N
  simpa using cupKFun_zero_eq_awCup a b β

/-- Evaluate the cup product when the first factor has gained a degree. -/
lemma cupZero_awLeft {p q : ℕ} {m : SimplexCategory}
    (a : (⦋p + 1⦌ ⟶ m) → ZMod 2) (b : (⦋q⦌ ⟶ m) → ZMod 2) (β : ⦋p + q + 1⦌ ⟶ m) :
    cupKFun (p := p + 1) (q := q) (N := p + q + 1) (k := 0) (by omega) a b β =
      a (awFront p q ≫ β) * b (awBack p q ≫ β) := by
  rw [awFront_eq, awBack_eq]
  exact cupZero_cast (by omega) a b β

end HigherToposTheory.WielandTower
