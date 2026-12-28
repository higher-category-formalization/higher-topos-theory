module

public import HigherToposTheory.Chapter7.WielandPointGroup
public import HigherToposTheory.Chapter7.WielandRelCylinder
import HigherToposTheory.Chapter7.WielandTowerClasses

/-!
# Pointed representatives in the Wieland tower

For HTT Warning 7.2.2.31, compute sums on the actual coordinate maps and
recover a cylinder fixed at the basepoint when a coordinate class vanishes.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} (x : X _⦋0⦌) {m : ℕ} (f : X ⟶ EM m)
    (hf : f.app _ x = zeroVertex (ZMod 2) m)

/-- The pointed class represented by a cocycle vanishing at the chosen vertex. -/
def pointRep : PointH x m :=
  (RelativeMorphism.ofSimplex₀ f x (zeroVertex (ZMod 2) m) hf).homotopyClass

/-- Addition of pointed representatives induces addition of their classes. -/
theorem pointRep_add (g : X ⟶ EM m) (hg : g.app _ x = zeroVertex (ZMod 2) m)
    (hfg : (emAdd f g).app _ x = zeroVertex (ZMod 2) m) :
    pointRep x (emAdd f g) hfg = pointRep x f hf + pointRep x g hg := by
  apply forgetPoint_injective x m
  exact (forgetPoint_add x m (pointRep x f hf) (pointRep x g hg)).symm

/-- The constant zero cocycle represents zero in every degree. -/
theorem pointRep_zero (m : ℕ) : pointRep x (emZero m) rfl = 0 := rfl

/-- A pointed cocycle represents zero exactly when it contracts relative to the vertex. -/
theorem pointRep_eq_zero_iff :
    pointRep x f hf = 0 ↔ RelCylinder (.ofSimplex x) f (emZero m) := by
  let u := RelativeMorphism.ofSimplex₀ f x (zeroVertex (ZMod 2) m) hf
  let v := RelativeMorphism.ofSimplex₀ (emZero m) x (zeroVertex (ZMod 2) m) rfl
  refine Iff.trans ?_ (RelCylinder.iff_homotopy u v).symm
  exact ⟨homotopy_of_class_eq u v, fun ⟨H⟩ => H.eq⟩

end HigherToposTheory.WielandTower
