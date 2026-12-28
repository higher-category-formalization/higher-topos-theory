module

public import HigherToposTheory.Chapter7.WielandCyclicPullInduction
public import HigherToposTheory.Chapter7.WielandGEM
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Cyclic pullback into products of cocycle complexes

For HTT Warning 7.2.2.31, the cohomological bound on the intermediate
space applies separately to each coordinate, even in an infinite product.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

open ClassifyingSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- A pointed map from the cyclic nerve through a space of bounded pointed
mod-two cohomology to a product of cocycle complexes is strictly constant. -/
theorem product (a : PMap b2 x) (D : ℕ) (h : ∀ k : ℕ, D < k → Subsingleton (PointH x k))
    {ι : Type} {d : ι → ℕ} (j : PMap x (gemPoint d)) :
    a.map ≫ j.map = SSet.const (gemPoint d) := by
  refine Fan.IsLimit.hom_ext (gemIsLimit d) _ _ fun i ↦ ?_
  change (a.map ≫ j.map) ≫ gemProjection d i = SSet.const (gemPoint d) ≫ gemProjection d i
  rw [Category.assoc, SSet.const_comp]
  exact vanish a D h (d i) (j.map ≫ gemProjection d i)
    (congrFun (pointedMapEquiv _ _ j).property i)

end HigherToposTheory.WielandTower.CyclicPull
