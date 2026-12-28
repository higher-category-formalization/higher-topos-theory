module

public import HigherToposTheory.Chapter7.WielandSeedCupProduct
public import HigherToposTheory.Chapter7.WielandPointAction
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Diagonal products at the first Wieland comparison

For HTT Warning 7.2.2.31, the top square computes the diagonal term
in the multiplicativity test for a split section.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedBasis

open SeedCup

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- The pointed cup square is the top Steenrod square, including in degree zero. -/
theorem product_self {p : ℕ} (a : PointH x p) :
    product a a = pointSqLinear x p p a := by
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  have hf := (pointedMapEquiv x _ f).property
  have hc := cup_point x f.map f.map hf hf
  exact (product_rep x f.map f.map hf hf hc).trans (cup_diagonal x f.map hf hc)

end HigherToposTheory.WielandTower.SeedBasis
