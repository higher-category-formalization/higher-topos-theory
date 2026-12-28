module

public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandEndpointCycle

/-!
# Coboundaries in pointed mod-two cohomology

For the cycle detection argument in HTT Warning 7.2.2.31, the primitive
need not vanish at the basepoint. This matters for degree-zero primitives.
-/

public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower.CycleDetect

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n : ℕ}

/-- Every coboundary represents zero, including the coboundary of a zero-cochain. -/
theorem boundary_zero (x : X _⦋0⦌) (c : X ⟶ cochains (ZMod 2) n)
    (h : (c ≫ coboundaryToCocycles (ZMod 2) n).app _ x = zeroVertex (ZMod 2) (n + 1)) :
    pointRep x (c ≫ coboundaryToCocycles (ZMod 2) n) h = 0 := by
  symm
  apply (pointClass_eq_iff_homotopy x (n := n + 1)
    (.ofSimplex₀ (emZero (n + 1)) x _ rfl)
    (.ofSimplex₀ (c ≫ coboundaryToCocycles (ZMod 2) n) x _ h)).mpr
  refine ⟨⟨coPath c ≫ coboundaryToCocycles (ZMod 2) n, ?_, rfl, ?_⟩⟩
  · exact (ι₀_coPath_assoc c _).trans (coZero_comp_coboundary n)
  · ext ⟨k⟩ ⟨⟨y, hy⟩, _⟩
    exact hy.elim

end HigherToposTheory.WielandTower.CycleDetect
