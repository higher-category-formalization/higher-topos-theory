module

public import HigherToposTheory.Chapter7.WielandZeroTestMinor
public import HigherToposTheory.Chapter7.WielandTwoRankRank
import HigherToposTheory.Chapter7.WielandTwoRankSpan
import HigherToposTheory.Chapter7.WielandVertexMixLaws
import Mathlib.Algebra.Module.ZMod

/-!
# Degree-zero rank in the unshifted Wieland tower

For HTT Warning 7.2.2.31, evaluation at all vertices detects pointed classes
in degree zero, with no finiteness assumption on the set of components.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ZeroTest

open SeedKernel VertexMix

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- The unshifted kernel condition bounds pointed degree-zero cohomology by rank one. -/
public theorem rank_bound (E : Evaluated x) (hk : E.R.Kernel) :
    Module.rank (ZMod 2) (PointH x 0) ≤ 1 := by
  let L : PointH x 0 →+ (X _⦋0⦌ → ZMod 2) :=
    { toFun := ev
      map_zero' := funext (ev_zero x)
      map_add' := fun a b => funext (ev_add a b) }
  exact TwoRank.rank_source (L.toZModLinearMap 2) (TwoRank.one_generator _ (minor E hk))
    (fun _ _ e => ev_ext (congrFun e))

end HigherToposTheory.WielandTower.ZeroTest
