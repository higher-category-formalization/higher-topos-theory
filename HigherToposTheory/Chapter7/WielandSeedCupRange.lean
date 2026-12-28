module

public import Mathlib.Algebra.Module.Submodule.Range
public import HigherToposTheory.Chapter7.WielandSeedCupHull
import HigherToposTheory.Chapter7.WielandRestrictedSpanCup
import all HigherToposTheory.Chapter7.WielandRestrictedSpanImage

/-!
# Cup products in the range of a pointed pullback

For the initial comparison in HTT Warning 7.2.2.31, apply closure after
restriction to the identity map. This also gives closure of the section
image once it agrees degreewise with the projection range.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

variable {W V : SSet.{0}} {w : W _⦋0⦌} {v : V _⦋0⦌}

/-- The range of pointed pullback is closed under mixed-degree cup products. -/
theorem cupClosed_range (p : PMap w v) :
    CupClosed (fun k a => a ∈ LinearMap.range (pointPullLinear p k)) := by
  let q : PMap w w := RelativeMorphism.ofSimplex₀ (𝟙 W) w w rfl
  have hid (k : ℕ) (a : PointH w k) : pointPullLinear q k a = a := by
    obtain ⟨f, rfl⟩ := a.eq_homotopyClass
    rfl
  have iff_range (k : ℕ) (a : PointH w k) :
      RestrictedSpan.FromBase p q k a ↔ a ∈ LinearMap.range (pointPullLinear p k) := by
    simp only [RestrictedSpan.FromBase, hid, LinearMap.mem_range, eq_comm]
  intro i j f g hf hg hc ha hb
  exact (iff_range _ _).mp (RestrictedSpan.FromBase.cup
    ((iff_range _ _).mpr ha) ((iff_range _ _).mpr hb) hc)

/-- Transfer cup closure along a degreewise characterization of a pullback range. -/
theorem cupClosed_of_range (p : PMap w v) (P : ∀ k, PointH w k → Prop)
    (h : ∀ k a, P k a ↔ a ∈ LinearMap.range (pointPullLinear p k)) : CupClosed P := by
  intro i j f g hf hg hc ha hb
  exact (h _ _).mpr (cupClosed_range p f g hf hg hc ((h _ _).mp ha) ((h _ _).mp hb))

end HigherToposTheory.WielandTower.SeedCup
