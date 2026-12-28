module

public import HigherToposTheory.Chapter7.WielandFiniteInputDimension
public import HigherToposTheory.Chapter7.WielandSingleInputCriterion
public import HigherToposTheory.Chapter7.WielandSingleInputDiscrete

/-!
# A single degree-zero coordinate in the Wieland tower

For HTT Warning 7.2.2.31, discreteness of the degree-zero coordinate
eliminates all positive-degree pointed cohomology classes.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleInput

open SimplicialEilenbergMacLane

/-- The pointed mod-two cohomology of the discrete coordinate vanishes in positive degrees. -/
theorem zero_high (k : ℕ) (hk : 0 < k) :
    Subsingleton (PointH (zeroVertex (ZMod 2) 0) k) := by
  have : (EM 0).HasDimensionLT 1 :=
    ⟨fun n hn => Set.eq_univ_of_forall (discrete_degenerate n hn)⟩
  exact FiniteInput.pointH_above _ 1 k hk

/-- A detected degree-zero coordinate suffices to compare the kernels in every degree. -/
theorem zero_kernel {X Y Z : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (π : PMap x y) (b : PMap z x) (c : PMap x (zeroVertex (ZMod 2) 0))
    (hs : ∀ k, LinearMap.range (pointPullLinear π k) = LinearMap.range (pointPullLinear c k))
    (hd : pointPullLinear b 0 (pointPullLinear c 0 (fundamental 0)) ≠ 0) :
    ∀ k, LinearMap.ker (pointPullLinear (b.comp π (by simp)) k) =
      LinearMap.ker (pointPullLinear π k) := by
  apply kernel_of_single π b c hs hd
  intro k hk u
  rw [(zero_high k hk).elim u 0, map_zero]

end HigherToposTheory.WielandTower.SingleInput
