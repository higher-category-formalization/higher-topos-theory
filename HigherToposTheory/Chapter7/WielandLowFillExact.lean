module

public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandEMPositive

/-!
# Exact degree-one cocycles in the Wieland tower

For HTT Warning 7.2.2.31, integrating along edges produces a primitive
whose value at the chosen vertex need not be prescribed.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LowFill

open SimplicialEilenbergMacLane

/-- A pointed degree-one coboundary represents zero for any choice of primitive. -/
theorem exact_zero {X : SSet.{0}} (x : X _⦋0⦌) (f : X ⟶ EM 1)
    (hf : f.app _ x = zeroVertex (ZMod 2) 1) (u : X ⟶ cochains (ZMod 2) 0)
    (hu : u ≫ coboundaryToCocycles (ZMod 2) 0 = f) : pointRep x f hf = 0 := by
  rw [← pointRep_zero x 1]
  symm
  unfold pointRep
  apply (pointClass_eq_iff_homotopy x _ _).mpr
  apply (RelCylinder.iff_homotopy (RelativeMorphism.botEquiv.symm _)
    (RelativeMorphism.botEquiv.symm _)).mp
  exact (relCylinder_emZero_succ_iff (m := 0) ⊥ f).mpr ⟨u, Subsingleton.elim _ _, hu⟩

end HigherToposTheory.WielandTower.LowFill
