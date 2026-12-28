module

public import HigherToposTheory.Chapter7.WielandPermutationAction
public import HigherToposTheory.Chapter7.WielandSpecializeTrivial
public import HigherToposTheory.Chapter7.WielandVertexDifference

/-!
# Filling translates of a four-output operation at the vertex
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange

/-- Permuting the outputs preserves the value of any degree-zero operation at the point. -/
theorem invariant (d : R ⟶ complex.X 0) (g : Exchange.S) :
    pt (d ≫ (rho g).f 0) = pt d := by
  calc
    _ = pt d ≫ (output g ⦋0⦌).f 0 := by
      rw [pt, pt, Category.assoc]
      exact congrArg (gen 0 ≫ ·) (Swap.act_val (outputMap g) 0 (d (1 : ZMod 2)) ⦋0⦌ 0)
    _ = pt d := by rw [trivial_output, Category.comp_id]

/-- The difference between a prescribed vertex and any translate is a boundary. -/
theorem vertex_fill (d : R ⟶ complex.X 0) :
    ∀ g, ∃ y : R ⟶ complex.X 1, y ≫ complex.d 1 0 = d ≫ (rho g).f 0 + d :=
  Primitive.vertex rho d (invariant d)

end HigherToposTheory.WielandTower.FourOp.Specialize
