module

public import HigherToposTheory.Chapter7.WielandSeedKernelData

/-!
# A coordinate of the first fiber projection

For HTT Warning 7.2.2.31, project the first mapping fiber of an evaluated
unshifted seed to the factor indexed by a homogeneous class.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open StartTower JointTower SeedKernel SimplicialEilenbergMacLane

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

local notation "d" => (fun j : Σ k, (input z 0).grade k => Sigma.fst j)

/-- The pointed projection to the Eilenberg–MacLane factor indexed by `i`. -/
def coordinate (E : Evaluated z) (i : Σ k, (input z 0).grade k) :
    PMap (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) (zeroVertex (ZMod 2) i.1) :=
  (projection E.R.stage).comp
    (RelativeMorphism.ofSimplex₀ (gemProjection d i) (gemPoint d) _ rfl) (by simp; rfl)

/-- The underlying simplicial map projects the fiber and then takes the indexed coordinate. -/
theorem coordinate_map (E : Evaluated z) (i : Σ k, (input z 0).grade k) :
    (coordinate E i).map = (projection E.R.stage).map ≫ gemProjection d i := rfl

end HigherToposTheory.WielandTower.SingleTower
