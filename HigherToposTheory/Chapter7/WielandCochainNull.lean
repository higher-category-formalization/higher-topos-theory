module

public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Chapter7.WielandCochainPath

/-!
# Relative nullhomotopies of normalized cochains

For the Wieland tower, a primitive vanishing on a subcomplex must contract relative
to that subcomplex before applying the coboundary map.
-/

@[expose] public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A cochain vanishing on a subcomplex admits a homotopy from zero fixed there. -/
theorem relCylinder_coZero {X : SSet.{0}} {m : ℕ} (A : X.Subcomplex)
    (u : X ⟶ cochains (ZMod 2) m) (hu : A.ι ≫ u = coZero m) :
    RelCylinder A (coZero m) u :=
  ⟨coPath u, ι₀_coPath u, ι₁_coPath u, coPath_stationary A.ι u hu⟩

end HigherToposTheory.WielandTower
