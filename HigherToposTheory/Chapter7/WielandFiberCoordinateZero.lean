module

public import HigherToposTheory.Chapter7.WielandFiberKernel
public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Vanishing of attaching coordinates on the mapping fiber

For HTT Warning 7.2.2.31, the path coordinate of the mapping fiber contracts
the attaching map relative to the chosen vertex. Thus every pointed cocycle
pulled back from the attaching space vanishes on the fiber.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "v" => fiberPoint f x y hf
local notation "p" => fiberProj f y (pathStart Y) (pathEnd Y)

/-- The identity lift of the fiber projection contracts its composite with the
attaching map while fixing the fiber vertex. -/
theorem fiber_projection_null : RelCylinder (.ofSimplex v) (p ≫ f) (SSet.const y) := by
  let u := RelativeMorphism.ofSimplex₀ (p ≫ f) v y
    ((congrArg (f.app _) (fiberProj_fiberPoint f x y hf)).trans hf)
  apply (RelCylinder.iff_homotopy u RelativeMorphism.const).mpr
  apply (rel_iff u RelativeMorphism.const).mp
  exact (rel_iff_exists_fiberLift f x y hf p v (fiberProj_fiberPoint f x y hf)).mpr
    ⟨𝟙 _, by simp, by simp⟩

/-- Restricting a pointed attaching coordinate to the fiber gives zero in
pointed cohomology, including in degree zero. -/
theorem fiber_coordinate_zero {n : ℕ} (g : Y ⟶ EM n)
    (hg : g.app _ y = zeroVertex (ZMod 2) n) :
    pointPullLinear (RelativeMorphism.ofSimplex₀ p v x (fiberProj_fiberPoint f x y hf)) n
      (pointRep x (f ≫ g) ((congrArg (g.app _) hf).trans hg)) = 0 := by
  have h := (fiber_projection_null f x y hf).postcomp g
  rw [Category.assoc, const_comp, hg] at h
  exact (pointRep_eq_zero_iff v (p ≫ f ≫ g)
    ((congrArg (g.app _) ((congrArg (f.app _) (fiberProj_fiberPoint f x y hf)).trans hf)).trans hg)).mpr h

end HigherToposTheory.WielandTower
