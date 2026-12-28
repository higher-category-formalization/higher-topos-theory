module

public import HigherToposTheory.Chapter7.WielandGEMBasisGenerated

/-!
# Splitting off a coordinate of a Wieland product

For HTT Warning 7.2.2.31, distinguish generation by coordinate classes
from generation by all classes pulled back from the two factors of a split.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open GEMBasis SeedCup SeedKernel JointTower StartTower SimplicialEilenbergMacLane

variable {ι : Type} (e : ι → ℕ)

/-- A coordinate class, transported to its specified degree. -/
@[expose] def Coord (k : ℕ) (a : PointH (gemPoint e) k) : Prop :=
  ∃ i : ι, ∃ h : e i = k, cast (congrArg (PointH (gemPoint e)) h) (cls e i) = a

/-- The pointed projection to the factor indexed by `i`. -/
@[expose] noncomputable def proj (i : ι) : PMap (gemPoint e) (zeroVertex (ZMod 2) (e i)) :=
  RelativeMorphism.ofSimplex₀ (gemProjection e i) _ _ rfl

/-- Classes pulled back from the chosen coordinate or its complementary product. -/
@[expose] def Factors (i : ι) (k : ℕ) (a : PointH (gemPoint e) k) : Prop :=
  a ∈ LinearMap.range (pointPullLinear (proj e i) k) ∨
    a ∈ LinearMap.range (pointPullLinear (gemRestrict e (fun j => j ≠ i)) k)

/-- The two factors generate under sums, squares and cup products. -/
@[expose] def Binary (i : ι) : Prop :=
  ∀ k a, Hull (Factors e i) k a

theorem coord_cls (i : ι) : Coord e (e i) (cls e i) :=
  ⟨i, rfl, rfl⟩

/-- Coordinate generation is precisely membership of every class in the coordinate hull. -/
theorem generates_iff : Generates e ↔ ∀ k a, Hull (Coord e) k a :=
  Iff.rfl

end HigherToposTheory.WielandTower.FiniteGEM
