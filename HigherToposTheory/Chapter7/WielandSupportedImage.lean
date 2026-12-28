module

public import HigherToposTheory.Chapter7.WielandComparisonComposite
public import HigherToposTheory.Chapter7.WielandComparisonHomotopy
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Restricting the first projection to supported coordinates

For HTT Warning 7.2.2.31, it suffices that extension after restriction
recovers the projection up to pointed homotopy. This controls the image
on all pointed cohomology classes, including those outside the generators.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

/-- If restriction along `r` gives `g` and extension along `i` recovers `f`
up to pointed homotopy, the two pullbacks have the same image in every degree. -/
theorem supported_image {X Y Z : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (f : PMap x y) (g : PMap x z) (r : PMap y z) (i : PMap z y)
    (hr : f.map ≫ r.map = g.map)
    (hi : RelCylinder (.ofSimplex x) f.map (g.map ≫ i.map)) :
    ∀ n, LinearMap.range (pointPullLinear f n) = LinearMap.range (pointPullLinear g n) := by
  intro n
  apply le_antisymm
  · rw [pointPullLinear_of_rel f (g.comp i (by simp)) hi n, pointPullLinear_comp i g n]
    exact LinearMap.range_comp_le_range _ _
  · have h : (f.comp r (by simp) : PMap x z) = g := RelativeMorphism.ext hr
    rw [← h, pointPullLinear_comp r f n]
    exact LinearMap.range_comp_le_range _ _

end HigherToposTheory.WielandTower
