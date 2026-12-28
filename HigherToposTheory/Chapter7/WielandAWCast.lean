module

public import HigherToposTheory.Chapter7.WielandEMAdd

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

end HigherToposTheory.WielandTower
