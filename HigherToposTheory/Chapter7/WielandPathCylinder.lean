module

public import HigherToposTheory.Chapter7.WielandFiberPoint

/-!
# From simplicial paths to homotopies in the Wieland tower

For the mapping path fiber in the argument for HTT Warning 7.2.2.31, a family
of paths gives a homotopy on the cylinder. The braiding moves the interval
from the left side of the internal-hom adjunction to the right side used by
simplicial homotopies.
-/

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed

namespace HigherToposTheory.WielandTower

variable {W Z Y : SSet.{0}}

/-- The cylinder map corresponding to a family of simplicial paths. -/
noncomputable def uncPath (p : Z ⟶ paths Y) : Z ⊗ Δ[1] ⟶ Y :=
  (β_ Z Δ[1]).hom ≫ uncurry p

@[simp]
theorem curry_uncPath (p : Z ⟶ paths Y) :
    curry ((β_ _ _).hom ≫ uncPath p) = p := by
  rw [uncPath, SymmetricCategory.symmetry_assoc, curry_uncurry]

@[simp]
theorem uncPath_curry (H : Z ⊗ Δ[1] ⟶ Y) :
    uncPath (curry ((β_ _ _).hom ≫ H)) = H := by
  rw [uncPath, uncurry_curry, SymmetricCategory.symmetry_assoc]

@[reassoc (attr := simp)]
theorem ι₀_uncPath (p : Z ⟶ paths Y) :
    SSet.ι₀ ≫ uncPath p = p ≫ pathStart Y := by
  rw [← curry_pathStart, curry_uncPath]

@[reassoc (attr := simp)]
theorem ι₁_uncPath (p : Z ⟶ paths Y) :
    SSet.ι₁ ≫ uncPath p = p ≫ pathEnd Y := by
  rw [← curry_pathEnd, curry_uncPath]

/-- Restricting a family of paths restricts its cylinder map in the first variable. -/
theorem uncPath_comp (a : W ⟶ Z) (p : Z ⟶ paths Y) :
    uncPath (a ≫ p) = a ▷ Δ[1] ≫ uncPath p := by
  rw [uncPath, uncPath, uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

/-- The constant family at the constant path gives a stationary homotopy. -/
@[simp]
theorem uncPath_const (y : Y _⦋0⦌) :
    uncPath (SSet.const (constantPath y) : Z ⟶ paths Y) = SSet.const y := by
  rw [← curry_const, uncPath_curry]

end HigherToposTheory.WielandTower
