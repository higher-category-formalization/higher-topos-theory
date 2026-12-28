module

public import HigherToposTheory.Chapter7.WielandGEMCylinder
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Contracting omitted coordinates in a Wieland product

For HTT Warning 7.2.2.31, restriction followed by extension by zero preserves
the pointed homotopy class if every omitted coordinate represents zero.
This condition also applies to omitted coordinates of degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Keep the coordinates in `P` fixed and contract all other coordinates
simultaneously relative to the chosen vertex. -/
theorem supported_contraction {ι : Type} {X : SSet.{0}} (x : X _⦋0⦌)
    (d : ι → ℕ) (P : ι → Prop) (f g : X ⟶ gem d) (hf : f.app _ x = gemPoint d)
    (hkeep : ∀ i, P i → g ≫ gemProjection d i = f ≫ gemProjection d i)
    (hoff : ∀ i, ¬ P i → g ≫ gemProjection d i = SSet.const (zeroVertex (ZMod 2) (d i)))
    (hnull : ∀ i, ¬ P i → pointRep x (f ≫ gemProjection d i)
      (congrArg ((gemProjection d i).app _) hf) = 0) :
    RelCylinder (.ofSimplex x) f g := by
  refine (relCylinder_gem_iff d _ f g).2 fun i => ?_
  by_cases hi : P i
  · rw [hkeep i hi]
    exact RelCylinder.refl _ _
  · rw [hoff i hi]
    exact (pointRep_eq_zero_iff x (f ≫ gemProjection d i)
      (congrArg ((gemProjection d i).app _) hf)).mp (hnull i hi)

end HigherToposTheory.WielandTower
