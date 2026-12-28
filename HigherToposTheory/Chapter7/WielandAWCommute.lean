module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandCochainPath
import HigherToposTheory.Chapter7.WielandAWCast
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Relative commutativity of the mod-two cup product

For the top-degree Adem test in the Wieland tower, cup-one gives a primitive
of the sum of the two product orders. It vanishes wherever the first input does.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {p q : ℕ}

/-- The normalized cup-one cochain of two cocycles. -/
noncomputable def cupOnePath (a : X ⟶ EM p) (b : X ⟶ EM (q + 1)) :
    X ⟶ cochains (ZMod 2) (p + q) where
  app m := TypeCat.ofHom fun x ↦
    ⟨cupKFun (p := p) (q := q + 1) (k := 1) (N := p + q) rfl (a.app m x).1.1 (b.app m x).1.1,
      isNormalized_cupKFun _ (a.app m x).1.2 (b.app m x).1.2⟩
  naturality m l θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext β
    change cupKFun (p := p) (q := q + 1) (k := 1) (N := p + q) rfl
      (a.app l (X.map θ x)).1.1 (b.app l (X.map θ x)).1.1 β = _
    rw [a.naturality_apply, b.naturality_apply]
    exact cupKFun_comp _ (a.app m x).1.1 (b.app m x).1.1 θ.unop β

/-- Cup-one restricts to zero on the zero locus of its first input. -/
theorem cupOnePath_zero (A : X.Subcomplex) (a : X ⟶ EM p) (b : X ⟶ EM (q + 1))
    (h : A.ι ≫ a = emZero p) :
    A.ι ≫ cupOnePath a b = coZero (p + q) := by
  change cupOnePath (A.ι ≫ a) (A.ι ≫ b) = _
  rw [h]
  ext m x
  apply Subtype.ext
  exact cupKFun_zero_left (p := p) (q := q + 1) (k := 1) rfl _

/-- The coboundary of cup-one measures the failure of strict commutativity. -/
theorem cupOnePath_coboundary (a : X ⟶ EM p) (b : X ⟶ EM (q + 1)) :
    cupOnePath a b ≫ coboundaryToCocycles (ZMod 2) (p + q) =
      emAdd (cupKCocycles a b)
        (cupKCocycles b a ≫ eqToHom (congrArg EM (Nat.add_comm (q + 1) p))) := by
  ext m x
  apply Subtype.ext
  apply Subtype.ext
  change cobdry (cupKFun (p := p) (q := q + 1) (k := 1) (N := p + q) rfl
    (a.app m x).1.1 (b.app m x).1.1) = _
  rw [cobdry_cupKFun_succ (k := 0) (N := p + q), (a.app m x).2, (b.app m x).2, cupKFun_zero_left,
    cupKFun_zero_right, zero_add, zero_add]
  exact congrArg (((cupKCocycles a b).app m x).1.1 + ·)
    (cupCast_eval (Nat.add_comm (q + 1) p) b a x).symm

end HigherToposTheory.WielandTower
