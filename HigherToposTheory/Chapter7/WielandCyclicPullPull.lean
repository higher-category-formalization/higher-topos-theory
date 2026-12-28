module

public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.CyclicNerveCohomology
import HigherToposTheory.Chapter7.WielandCyclicPullInduction

/-!
# Cyclic pullback on pointed cohomology

For HTT Warning 7.2.2.31, strict vanishing on cocycles rules out detection
of any pointed mod-two class by a cyclic map into a bounded target.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

open ClassifyingSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- If pointed mod-two cohomology vanishes above a bound, every pointed map
from the order-two cyclic nerve induces the zero pullback in every degree. -/
theorem pull_zero (a : PMap b2 x) (D : ℕ)
    (h : ∀ k : ℕ, D < k → Subsingleton (PointH x k)) (n : ℕ) :
    pointPullLinear a n = 0 := by
  apply LinearMap.ext
  intro c
  obtain ⟨f, rfl⟩ := c.eq_homotopyClass
  change pointPull a n f.homotopyClass = pointZero b2 n
  rw [pointPull_mk]
  apply congrArg RelativeMorphism.homotopyClass
  exact RelativeMorphism.ext (vanish a D h n f.map (pointedMapEquiv _ _ f).property)

end HigherToposTheory.WielandTower.CyclicPull
