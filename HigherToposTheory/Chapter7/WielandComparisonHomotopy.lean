module

public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Pointed homotopy invariance of comparison pullbacks

In the tower comparison for HTT Warning 7.2.2.31, a cylinder fixing the
basepoint lets us replace the attaching coordinate by a constant after
restriction to the next fiber.
-/

@[expose] public noncomputable section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X V : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌}

/-- Pointed homotopic maps induce equal pullbacks in every degree. -/
theorem pointPullLinear_of_rel (a b : PMap v x)
    (h : RelCylinder (.ofSimplex v) a.map b.map) (n : ℕ) :
    pointPullLinear a n = pointPullLinear b n := by
  obtain ⟨H⟩ := (RelCylinder.iff_homotopy a b).mp h
  apply LinearMap.ext
  intro c
  change pointPull a n c = pointPull b n c
  obtain ⟨g, rfl⟩ := c.eq_homotopyClass
  rw [pointPull_mk, pointPull_mk]
  exact (H.postcomp g (by simp)).eq

end HigherToposTheory.WielandTower
