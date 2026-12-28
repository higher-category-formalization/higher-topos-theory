module

public import HigherToposTheory.Chapter7.WielandStartTowerSeed

/-!
# Coordinates of the initial comparison

For HTT Warning 7.2.2.31, both the initial comparison and the projection of
its strict lift represent the class indexing each generator at or above the shift.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.StartTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {t : ℕ}

local notation "D" => (fun i => coverDegrees (input z t) 0 i - (0 + t))
local notation "F" => generatorDegree (input z t) 1 (0 + t)

/-- The initial comparison reads each generator as its indexing class. -/
theorem Seed.coordinate (R : Seed z t) (i : Σ k, (input z t).grade k) (hi : 0 + t ≤ i.1) :
    pointRep z (R.j.map ≫ gemProjection D i)
      (congrFun (pointedMapEquiv z _ R.j).property i) = i.2 hi := by
  exact (R.reads i hi).trans (congrArg (fun a : (input z t).grade i.1 => a hi)
    (freeLift_gen (coverDegrees (input z t) 0) (input z t) (fun p => p.2) i))

/-- The strict lift reads the same classes after projection to the zeroth product. -/
theorem Seed.lift_coordinate (R : Seed z t) (i : Σ k, (input z t).grade k) (hi : 0 + t ≤ i.1) :
    pointRep z ((R.b.map ≫ fiberProj R.q (gemPoint F) (pathStart _) (pathEnd _)) ≫
      gemProjection D i) (by rw [R.over]; exact congrFun (pointedMapEquiv z _ R.j).property i) =
        i.2 hi := by
  simp only [R.over]
  exact R.coordinate i hi

end HigherToposTheory.WielandTower.StartTower
