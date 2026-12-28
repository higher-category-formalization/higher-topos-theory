module

public import HigherToposTheory.Chapter7.WielandSeedCupSection

/-!
# Values of the section at the first Wieland comparison

For HTT Warning 7.2.2.31, a pointed class on the first fiber belongs to
the section image exactly when restriction followed by the section fixes it.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel JointTower StartTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- Evaluate the section on an unshifted pointed class. -/
noncomputable def Split.value (D : Split E) (k : ℕ) (a : PointH z k) :
    PointH (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) k :=
  D.S.map k (fun _ => a) (Nat.zero_le k)

/-- Restriction along the strict lift recovers the original class. -/
theorem Split.left_value (D : Split E) (k : ℕ) (a : PointH z k) :
    pointPullLinear E.R.b k (D.value k a) = a :=
  congrFun (D.left k (fun _ => a)) (Nat.zero_le k)

/-- The section image consists of the fixed points of section after restriction. -/
theorem Split.image_value_iff (D : Split E) (k : ℕ)
    (a : PointH (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) k) :
    D.Image k a ↔ D.value k (pointPullLinear E.R.b k a) = a := by
  constructor
  · rintro ⟨u, rfl⟩
    exact congrArg (D.value k) (D.left_value k (u (Nat.zero_le k)))
  · exact fun h => ⟨fun _ => pointPullLinear E.R.b k a, h⟩

end HigherToposTheory.WielandTower.SeedCup
