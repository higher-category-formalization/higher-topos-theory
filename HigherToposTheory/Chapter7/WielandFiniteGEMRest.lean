module

public import HigherToposTheory.Chapter7.WielandFiniteGEMData
import HigherToposTheory.Chapter7.WielandFiniteGEMHull

/-!
# Pullback from a subproduct of the Wieland product

For HTT Warning 7.2.2.31, restriction to a family of factors pulls each
retained coordinate class back to the corresponding original class.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open GEMBasis SeedCup SeedKernel JointTower StartTower

/-- If the retained coordinates generate, every class pulled back from the
subproduct belongs to the hull of the original coordinates. -/
theorem rest_mem {ι : Type} (e : ι → ℕ) (P : ι → Prop)
    (hg : Generates (fun j : Subtype P => e j.val)) (k : ℕ)
    (a : PointH (gemPoint (fun j : Subtype P => e j.val)) k) :
    Hull (Coord e) k (pointPullLinear (gemRestrict e P) k a) := by
  refine hull_pull (gemRestrict e P) (Coord e) (Coord (fun j : Subtype P => e j.val))
    ?_ k a ((generates_iff _).mp hg k a)
  rintro _ _ ⟨i, rfl, rfl⟩
  have h : pointPullLinear (gemRestrict e P) (e i.val) (cls (fun j : Subtype P => e j.val) i) =
      cls e i.val :=
    congrArg RelativeMorphism.homotopyClass (RelativeMorphism.ext (gemRestrict_projection e P i))
  exact h.symm ▸ Hull.seed (coord_cls e i.val)

end HigherToposTheory.WielandTower.FiniteGEM
