module

public import HigherToposTheory.Chapter7.WielandSeedBasisLinear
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

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open JointTower SeedKernel StartTower SeedCup

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- The pointed cup square is the top Steenrod square, including in degree zero. -/
theorem product_self {p : ℕ} (a : PointH x p) :
    product a a = pointSqLinear x p p a := by
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  have hf := (pointedMapEquiv x _ f).property
  have hc := cup_point x f.map f.map hf hf
  exact (product_rep x f.map f.map hf hf hc).trans (cup_diagonal x f.map hf hc)

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- Every split section preserves the diagonal products of pointed classes. -/
theorem value_diagonal (D : Split E) (p : ℕ) (a : PointH z p) :
    D.value (p + p) (product a a) = product (D.value p a) (D.value p a) := by
  rw [product_self, product_self]
  exact value_square D p p a

end HigherToposTheory.WielandTower.SeedBasis
