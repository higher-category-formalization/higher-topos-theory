module

public import HigherToposTheory.Chapter7.WielandFinitePath
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Endpoints of simplicial paths in the Wieland tower

In the mapping path fiber used for HTT Warning 7.2.2.31, a path starts at
the image of a simplex and ends at the chosen basepoint. Currying puts the
interval on the left, so we first swap the factors of the homotopy cylinder.
-/

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories.PointwiseIsomorphisms (evaluation)

namespace HigherToposTheory.WielandTower

/-- Evaluate a simplicial path at vertex zero. -/
noncomputable def pathStart (Y : SSet.{0}) : paths Y ⟶ Y :=
  evaluation Δ[1] Y (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- Evaluate a simplicial path at vertex one. -/
noncomputable def pathEnd (Y : SSet.{0}) : paths Y ⟶ Y :=
  evaluation Δ[1] Y (SSet.stdSimplex.obj₀Equiv.symm 1)

variable {X Y : SSet.{0}}

@[reassoc (attr := simp)]
theorem curry_pathStart (H : X ⊗ Δ[1] ⟶ Y) :
    curry ((β_ _ _).hom ≫ H) ≫ pathStart Y = SSet.ι₀ ≫ H := by
  change SSet.ι₀ ≫ (β_ X Δ[1]).hom ≫ Δ[1] ◁ curry ((β_ _ _).hom ≫ H) ≫ (ihom.ev Δ[1]).app Y = _
  rw [whiskerLeft_curry_ihom_ev_app, SymmetricCategory.symmetry_assoc]

@[reassoc (attr := simp)]
theorem curry_pathEnd (H : X ⊗ Δ[1] ⟶ Y) :
    curry ((β_ _ _).hom ≫ H) ≫ pathEnd Y = SSet.ι₁ ≫ H := by
  change SSet.ι₁ ≫ (β_ X Δ[1]).hom ≫ Δ[1] ◁ curry ((β_ _ _).hom ≫ H) ≫ (ihom.ev Δ[1]).app Y = _
  rw [whiskerLeft_curry_ihom_ev_app, SymmetricCategory.symmetry_assoc]

end HigherToposTheory.WielandTower
