module

public import HigherToposTheory.Chapter7.WielandGEMCylinder
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Pointed nullhomotopies into Wieland's cocycle products

For the consecutive maps in the resolution tower of HTT Warning 7.2.2.31,
it suffices to test the pointed classes of the composite on each generator.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X : SSet.{0}} {ι : Type} (x : X _⦋0⦌) (d : ι → ℕ)
    (f : X ⟶ gem d) (hf : f.app _ x = gemPoint d)

/-- A pointed map into the product is pointed nullhomotopic exactly when
every projected cocycle represents zero, including in degree zero. -/
theorem relCylinder_gem_zero_iff_pointRep :
    RelCylinder (.ofSimplex x) f (SSet.const (gemPoint d)) ↔
      ∀ i, pointRep x (f ≫ gemProjection d i)
        (congrArg ((gemProjection d i).app _) hf) = 0 :=
  (relCylinder_gem_iff d _ f _).trans (forall_congr' fun i =>
    (pointRep_eq_zero_iff x (f ≫ gemProjection d i)
      (congrArg ((gemProjection d i).app _) hf)).symm)

/-- Assemble the vanishing generator tests into one cylinder fixed at the basepoint. -/
theorem relCylinder_gem_zero_of_pointRep
    (h : ∀ i, pointRep x (f ≫ gemProjection d i)
      (congrArg ((gemProjection d i).app _) hf) = 0) :
    RelCylinder (.ofSimplex x) f (SSet.const (gemPoint d)) :=
  (relCylinder_gem_zero_iff_pointRep x d f hf).2 h

end HigherToposTheory.WielandTower
