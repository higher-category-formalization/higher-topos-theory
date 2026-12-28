module

public import HigherToposTheory.Chapter7.WielandUniversalSides
public import HigherToposTheory.Chapter7.WielandUnarySuspension
import HigherToposTheory.Chapter7.WielandCochainInterpolate

/-!
# Reading unary suspension on the cocycle fiber

For HTT Warning 7.2.2.31, compare the image of the universal cochain path
under a primitive with the cochain path of its restriction to cocycles.
Their coboundaries give the two loops in the graph of suspension.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The restriction of a pointed universal primitive represents the suspended operation. -/
theorem UniversalPrimitive.read {n k : ℕ} {f : EM (n+1) ⟶ EM (k+1)}
    {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k} (h : UniversalPrimitive f u)
    (hf : f.app _ (zeroVertex (ZMod 2) (n+1)) = zeroVertex (ZMod 2) (k+1))
    (g : EM n ⟶ EM k) (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) k)
    (he : g ≫ (cocycles (ZMod 2) k).ι = (cocycles (ZMod 2) n).ι ≫ u) :
    unarySuspension n k (pointRep (zeroVertex (ZMod 2) (n+1)) f hf) =
      pointRep (zeroVertex (ZMod 2) n) g hg := by
  refine (unarySuspension_eq_iff _ _).mpr ⟨f, g, hf, hg, rfl, rfl, ?_⟩
  unfold loopCoboundary
  rw [Category.id_comp, Category.assoc, ← h.boundary, ← Category.assoc]
  exact (relCylinder_cochains _ _ _ (h.path_sides g he)).postcomp
    (coboundaryToCocycles (ZMod 2) k)

end HigherToposTheory.WielandTower
