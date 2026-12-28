module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandCochainPath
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

end HigherToposTheory.WielandTower
