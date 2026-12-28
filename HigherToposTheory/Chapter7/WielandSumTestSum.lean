module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Coordinate sums for pointed tests in HTT Warning 7.2.2.31
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution GEMBasis

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- A pointed map into the product can realize the sum of the two pullbacks on every
coordinate class, including those in degree zero. -/
theorem exists_sum {ι : Type} (d : ι → ℕ) (p q : PMap x (gemPoint d)) :
    ∃ r : PMap x (gemPoint d), ∀ i, pointPullLinear r (d i) (cls d i) =
      pointPullLinear p (d i) (cls d i) + pointPullLinear q (d i) (cls d i) := by
  choose f hf using fun i =>
    (pointPullLinear p (d i) (cls d i) + pointPullLinear q (d i) (cls d i)).eq_homotopyClass
  have hfx := fun i => (pointedMapEquiv x _ (f i)).property
  exact ⟨RelativeMorphism.ofSimplex₀ (gemLift d fun i => (f i).map) x _ (funext hfx),
    hf⟩

end HigherToposTheory.WielandTower.SumTest
