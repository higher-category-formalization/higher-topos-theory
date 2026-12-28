module

public import HigherToposTheory.Chapter7.WielandCyclicPullFactor
public import HigherToposTheory.Chapter7.WielandCyclicPullPull
public import HigherToposTheory.Chapter7.WielandCyclicPullUnique
public import HigherToposTheory.Chapter7.WielandCyclicPullProduct

/-!
# The first comparison lift on the cyclic nerve

Bounded pointed cohomology forces the primary coordinates of every
cyclic map to vanish strictly. The strict lift therefore determines a
unique loop term. The loop term may still contain additional information.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

open ClassifyingSteenrod WielandUnstableSquares WielandUnstableSquares.TensorResolution
open StartTower

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Every comparison seed has a unique loop term on a pointed cyclic map. -/
theorem unique_factor (a : PMap b2 x) (D : ℕ)
    (h : ∀ k : ℕ, D < k → Subsingleton (PointH x k)) {t : ℕ} (R : Seed x t) :
    ∃! l : B2 ⟶ loopFiber (gemPoint (generatorDegree (input x t) 1 (0 + t))),
      l.app _ b2 = loopPoint _ ∧
        l ≫ loopInclusion R.q _ _ R.hq.point = a.map ≫ R.b.map := by
  obtain ⟨l, hl, he⟩ := factor a D h R
  refine ⟨l, ⟨hl, he⟩, fun m hm => ?_⟩
  let := loop_mono R.q _ _ R.hq.point
  exact (cancel_mono (loopInclusion R.q _ _ R.hq.point)).mp (hm.2.trans he.symm)

/-- Pointed cohomology cannot distinguish two cyclic maps to a bounded target. -/
theorem indistinguishable (a b : PMap b2 x) (D : ℕ)
    (h : ∀ k : ℕ, D < k → Subsingleton (PointH x k)) (n : ℕ) :
    pointPullLinear a n = pointPullLinear b n :=
  (pull_zero a D h n).trans (pull_zero b D h n).symm

end HigherToposTheory.WielandTower.CyclicPull
