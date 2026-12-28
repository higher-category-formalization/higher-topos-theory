module

public import HigherToposTheory.Chapter7.WielandModelFour
public import HigherToposTheory.Chapter7.WielandModelPositive
public import HigherToposTheory.Chapter7.WielandModelZero
public import HigherToposTheory.Chapter7.WielandModelCorner

/-!
# Primitives in the fourfold tensor of normalized simplex chains

The contraction fills every positive cycle. In degree zero the same
argument applies to the part that dies under projection to a point.
-/

public section
open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp

variable (m : SimplexCategory) {V : ModuleCat.{0} (ZMod 2)}

/-- The value of a positive cycle on one simplex admits a primitive. -/
theorem fill_positive (n : ℕ) (z : V ⟶ (T m).X (n+1))
    (hz : z ≫ (T m).d (n+1) n = 0) :
    ∃ y : V ⟶ (T m).X (n+2), y ≫ (T m).d (n+2) (n+1) = z :=
  fill_supported (outputContraction m) (output_supported m) n z hz

/-- A degree-zero value projecting to zero at the point admits a primitive. -/
theorem fill_reduced (z : V ⟶ (T m).X 0)
    (hz : z ≫ (Tmap (SimplexCategory.const m ⦋0⦌ 0)).f 0 = 0) :
    ∃ y : V ⟶ (T m).X 1, y ≫ (T m).d 1 0 = z :=
  fill_kernel (outputContraction m) z (projection_kernel m z hz)

end HigherToposTheory.WielandTower.FourOp
