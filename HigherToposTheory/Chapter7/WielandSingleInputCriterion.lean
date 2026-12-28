module

public import HigherToposTheory.Chapter7.WielandSingleInputDetect
public import HigherToposTheory.Chapter7.WielandComparisonComposite
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# The comparison kernel for a single coordinate

In the tower for HTT Warning 7.2.2.31, suppose the projection image comes
from one mod-two Eilenberg–MacLane coordinate. Detection of its fundamental
class suffices through its defining degree. Only higher degrees need a
separate vanishing argument.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleInput

open SimplicialEilenbergMacLane

variable {X Y Z : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌} {n : ℕ}
  (π : PMap x y) (b : PMap z x) (c : PMap x (zeroVertex (ZMod 2) n))
  (hs : ∀ k, LinearMap.range (pointPullLinear π k) = LinearMap.range (pointPullLinear c k))

include hs in
private theorem kernel_of_detection (k : ℕ)
    (h : ∀ u, pointPullLinear b k (pointPullLinear c k u) = 0 → pointPullLinear c k u = 0) :
    LinearMap.ker (pointPullLinear (b.comp π (by simp)) k) =
      LinearMap.ker (pointPullLinear π k) := by
  rw [pointPullLinear_comp]
  refine le_antisymm ?_ (LinearMap.ker_le_ker_comp _ _)
  intro a ha
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at ha
  have hm : pointPullLinear π k a ∈ LinearMap.range (pointPullLinear c k) := by
    rw [← hs k]
    exact ⟨a, rfl⟩
  obtain ⟨u, hu⟩ := hm
  rw [LinearMap.mem_ker]
  rw [← hu] at ha ⊢
  exact h u ha

variable (hd : pointPullLinear b n (pointPullLinear c n (fundamental n)) ≠ 0)

include hs hd

/-- Through degree `n`, the comparison detects the entire projection image
as soon as it detects the fundamental class of the supporting coordinate. -/
theorem kernel_of_single_low (k : ℕ) (hk : k ≤ n) :
    LinearMap.ker (pointPullLinear (b.comp π (by simp)) k) =
      LinearMap.ker (pointPullLinear π k) :=
  kernel_of_detection π b c hs k (detects b c hd k hk)

/-- Vanishing of the coordinate pullback above degree `n` completes the
kernel condition for the pointed comparison. -/
theorem kernel_of_single (high : ∀ k, n < k → ∀ u, pointPullLinear c k u = 0) :
    ∀ k, LinearMap.ker (pointPullLinear (b.comp π (by simp)) k) =
      LinearMap.ker (pointPullLinear π k) := by
  intro k
  rcases le_or_gt k n with hk | hk
  · exact kernel_of_single_low π b c hs hd k hk
  · exact kernel_of_detection π b c hs k fun u _ => high k hk u

end HigherToposTheory.WielandTower.SingleInput
