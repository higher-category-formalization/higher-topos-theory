module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandSeedCupEvaluation
public import HigherToposTheory.Chapter7.WielandSeedCupValues
import HigherToposTheory.Chapter7.WielandSeedCupComparison
import HigherToposTheory.Chapter7.WielandSingleTowerRead

/-!
# Coordinate classes on the first Wieland fiber

For HTT Warning 7.2.2.31, each coordinate of the initial product evaluates
a free generator. Its pullback to the first fiber is the section value of
the indexing class, independently of the initial kernel condition.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GEMBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower SeedCup

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

local notation "d" => (fun j : Σ k, (input z 0).grade k => Sigma.fst j)

/-- Each coordinate class is the evaluation of the corresponding free generator. -/
theorem free_cls (E : Evaluated z) (i : Σ k, (input z 0).grade k) :
    Free E i.1 (cls d i) :=
  ⟨_, (E.reads i (Nat.zero_le _)).symm⟩

/-- Pulling back a coordinate along the first projection gives its section value. -/
theorem projection_value {E : Evaluated z} (D : Split E) (i : Σ k, (input z 0).grade k) :
    pointPullLinear (projection E.R.stage) i.1 (cls d i) = D.value i.1 (i.2 (Nat.zero_le _)) := by
  have h := (image_iff D i.1 _).mpr ⟨_, free_cls E i, rfl⟩
  exact ((D.image_value_iff i.1 _).mp h).symm.trans
    (congrArg (D.value i.1) (SingleTower.coordinate_read E i))

end HigherToposTheory.WielandTower.GEMBasis
