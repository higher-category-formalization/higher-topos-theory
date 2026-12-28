module

public import HigherToposTheory.Chapter7.WielandTwoTestDet
public import HigherToposTheory.Chapter7.WielandTwoRankFaithful
public import HigherToposTheory.Chapter7.WielandTwoRankRank
public import HigherToposTheory.Chapter7.WielandTwoRankSpan
public import HigherToposTheory.Chapter7.WielandTwoRankTransfer

/-!
# A rank obstruction for the unshifted evaluated comparison

The determinant identity forces all spherical restrictions to lie in one
line. On a pointed input with a unique edge, the restriction detects every
degree-two class. No finiteness hypothesis on the input is required.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoRank

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- All restrictions are multiples of the restriction of one class. -/
theorem generated (E : Evaluated x) (hk : E.R.Kernel) :
    ∃ a : PointH x 2, ∀ b : PointH x 2, ∃ c : ZMod 2, res x b = c • res x a :=
  one_generator (res x) (transfer fun _ _ hs ht => TwoTest.scalar E hk hs ht)

/-- The spherical image has rank at most one, even for an infinite input. -/
theorem spherical_rank (E : Evaluated x) (hk : E.R.Kernel) :
    Module.rank (ZMod 2) (LinearMap.range (res x)) ≤ 1 :=
  rank_bound _ (generated E hk)

/-- With a unique edge this bounds the entire pointed group in degree two. -/
theorem reduced_rank (E : Evaluated x) (hk : E.R.Kernel) (h : Subsingleton (X _⦋1⦌)) :
    Module.rank (ZMod 2) (PointH x 2) ≤ 1 :=
  rank_source _ (generated E hk) (faithful h)

end HigherToposTheory.WielandTower.TwoRank
