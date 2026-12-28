module

public import HigherToposTheory.Chapter7.WielandSeedKernelData
public import HigherToposTheory.Chapter7.WielandSupportedProduct

/-!
# Restricting the first Wieland product to selected classes

For HTT Warning 7.2.2.31, select coordinates of the first product by
membership in a family of pointed cohomology classes in each degree.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GEMBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

local notation "d" => (fun j : Σ k, (input z 0).grade k => Sigma.fst j)

/-- Retain a coordinate when its unshifted class belongs to the selected family. -/
@[expose] def keep (S : ∀ k, Set (PointH z k)) (i : Σ k, (input z 0).grade k) : Prop :=
  i.2 (Nat.zero_le _) ∈ S i.1

/-- The degree of a retained coordinate. -/
@[expose] def deg (S : ∀ k, Set (PointH z k)) (i : Subtype (keep S)) : ℕ :=
  i.val.1

/-- Project the first fiber to the product on the retained coordinates. -/
@[expose] noncomputable def restrict (E : Evaluated z) (S : ∀ k, Set (PointH z k)) :
    PMap (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) (gemPoint (deg S)) :=
  (projection E.R.stage).comp (gemRestrict d (keep S)) (by rfl)

/-- The pointed cohomology class represented by a coordinate projection. -/
@[expose] noncomputable def cls {ι : Type} (e : ι → ℕ) (i : ι) : PointH (gemPoint e) (e i) :=
  pointRep (gemPoint e) (gemProjection e i) rfl

/-- Restriction preserves the pullback of each retained coordinate class. -/
theorem pull_cls (E : Evaluated z) (S : ∀ k, Set (PointH z k)) (i : Subtype (keep S)) :
    pointPullLinear (restrict E S) (deg S i) (cls (deg S) i) =
      pointPullLinear (projection E.R.stage) i.val.1 (cls d i.val) := by
  rfl

end HigherToposTheory.WielandTower.GEMBasis
