module

public import HigherToposTheory.Chapter7.WielandOpDiff
public import HigherToposTheory.Chapter7.WielandOpSquare

/-!
# The chain complex of natural four-output operations

In degree zero the operations are chain maps. In positive degrees the
differential is the restriction of the boundary on raw families.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet
namespace HigherToposTheory.WielandTower.FourOp
noncomputable section

/-- The nonnegative complex of natural operations on normalized simplex chains. -/
def complex : Target :=
  ChainComplex.of Obj diff fun k => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (diff k (diff (k+1) z)).val = 0
    rw [diff_val, diff_val, bd_bd]

@[simp]
theorem complex_d (k : ℕ) : complex.d (k+1) k = diff k :=
  ChainComplex.of_d Obj diff k

end
end HigherToposTheory.WielandTower.FourOp
