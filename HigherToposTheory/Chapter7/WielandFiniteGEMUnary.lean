module

public import HigherToposTheory.Chapter7.WielandFiniteGEMData
public import HigherToposTheory.Chapter7.WielandUnaryGenerated
import HigherToposTheory.Chapter7.WielandFiniteGEMHull
import HigherToposTheory.Chapter7.WielandPointGenerator

/-!
# Unary classes on a coordinate of the Wieland product

For HTT Warning 7.2.2.31, the fundamental class pulls back to the chosen
coordinate class. This transports unary generation in every degree.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open SimplicialEilenbergMacLane SeedCup

/-- Pulling a generated unary class back along a projection gives a class
in the hull of the product coordinates. -/
theorem unary_mem {ι : Type} (e : ι → ℕ) (i : ι) (k : ℕ)
    (a : PointH (zeroVertex (ZMod 2) (e i)) k) (ha : UnaryGenerated (e i) k a) :
    Hull (Coord e) k (pointPullLinear (proj e i) k a) := by
  let G (j : ℕ) (b : PointH (zeroVertex (ZMod 2) (e i)) j) : Prop :=
    ∃ h : e i = j, cast (congrArg (PointH (zeroVertex (ZMod 2) (e i))) h)
      (pointedGenerator (e i)) = b
  refine hull_pull (proj e i) (Coord e) G ?_ k a ?_
  · rintro _ _ ⟨rfl, rfl⟩
    exact Hull.seed (coord_cls e i)
  · induction ha with
    | fundamental => exact Hull.seed ⟨rfl, rfl⟩
    | zero j => exact Hull.zero j
    | add _ _ ih₁ ih₂ => exact Hull.add ih₁ ih₂
    | square j _ ih => exact Hull.square j ih
    | cup f g hf hg hc _ _ ih₁ ih₂ => exact Hull.cup f g hf hg hc ih₁ ih₂

end HigherToposTheory.WielandTower.FiniteGEM
