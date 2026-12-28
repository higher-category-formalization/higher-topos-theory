module

public import HigherToposTheory.Chapter7.WielandComparisonComposite
public import HigherToposTheory.Chapter7.WielandRestrictedSpanImage
import all HigherToposTheory.Chapter7.WielandRestrictedSpanImage

/-!
# Lifting restricted classes from the base

For the tower in HTT Warning 7.2.2.31, equality of kernels lets us detect
agreement after restriction by pulling back further along the comparison.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ImageBound

open RestrictedSpan

variable {X V W Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {w : W _⦋0⦌} {z : Z _⦋0⦌}

/-- Lift the comparison pullback of each class to the base, then detect the
vanishing of the difference after restriction along `q`. -/
theorem fromBase_of_ker (π : PMap v x) (q : PMap w v) (j : PMap z w) (n : ℕ)
    (hs : Function.Surjective (pointPullLinear ((j.comp q (by simp) : PMap z v).comp π (by simp)) n))
    (hk : LinearMap.ker (pointPullLinear (j.comp q (by simp)) n) =
      LinearMap.ker (pointPullLinear q n)) :
    ∀ a, FromBase π q n a := by
  intro a
  rw [pointPullLinear_comp π] at hs
  obtain ⟨b, hb⟩ := hs (pointPullLinear (j.comp q (by simp)) n a)
  refine ⟨b, ?_⟩
  rw [← LinearMap.sub_mem_ker_iff, ← hk, LinearMap.sub_mem_ker_iff]
  exact hb.symm

end HigherToposTheory.WielandTower.ImageBound
