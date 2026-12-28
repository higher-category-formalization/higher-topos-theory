module

public import HigherToposTheory.Chapter7.WielandFiniteInputDimension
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

end HigherToposTheory.WielandTower.SingleInput
