module

public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Evaluating pointed operations on representatives

For HTT Warning 7.2.2.31, evaluation is pullback of the operation class.
A cylinder fixed at the chosen vertex identifies the resulting pointed classes.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n k : ℕ}

/-- Pulling an operation back along a pointed cocycle evaluates it by composition. -/
theorem pull_pointRep (x : X _⦋0⦌) (a : X ⟶ EM n)
    (ha : a.app _ x = zeroVertex (ZMod 2) n) (g : EM n ⟶ EM k)
    (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) k) :
    pointPullLinear (RelativeMorphism.ofSimplex₀ a x _ ha) k (pointRep _ g hg) =
      pointRep x (a ≫ g) ((congrArg (g.app _) ha).trans hg) :=
  pointPull_mk (RelativeMorphism.ofSimplex₀ a x _ ha) k
    (RelativeMorphism.ofSimplex₀ g _ _ hg)

/-- A cylinder relative to the basepoint preserves the pointed class. -/
theorem pointRep_of_rel (x : X _⦋0⦌) {m : ℕ} (u v : X ⟶ EM m)
    (hu : u.app _ x = zeroVertex (ZMod 2) m)
    (hv : v.app _ x = zeroVertex (ZMod 2) m)
    (h : RelCylinder (.ofSimplex x) u v) : pointRep x u hu = pointRep x v hv := by
  obtain ⟨H⟩ := (RelCylinder.iff_homotopy (RelativeMorphism.ofSimplex₀ u x _ hu)
    (RelativeMorphism.ofSimplex₀ v x _ hv)).mp h
  exact H.eq

end HigherToposTheory.WielandTower
