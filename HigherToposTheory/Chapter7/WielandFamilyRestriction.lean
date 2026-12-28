module

public import HigherToposTheory.Chapter7.WielandLoopEvaluate
public import HigherToposTheory.Chapter7.WielandRelativeSides

/-!
# Restricting loop families in the Wieland mapping fiber

For the corrected coordinate in the tower argument for HTT Warning 7.2.2.31,
a family fixed on a subcomplex stays fixed under the loop inclusion.
Its evaluation is constant on both ends and over the entire subcomplex.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}}

/-- Including the family in the mapping fiber preserves its fixed subcomplex. -/
theorem loopFamily_inclusion_zero (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) (u : Z ⟶ loopFiber y) (A : Z.Subcomplex)
    (hu : A.ι ≫ u = SSet.const (loopPoint y)) :
    A.ι ≫ u ≫ loopInclusion f x y hf = SSet.const (fiberPoint f x y hf) := by
  rw [← Category.assoc, hu, const_comp, loopInclusion_point]

/-- Evaluating the family fixes all three branches of the relative cylinder. -/
theorem loopFamily_eval_zero (y : Y _⦋0⦌) (u : Z ⟶ loopFiber y) (A : Z.Subcomplex)
    (hu : A.ι ≫ u = SSet.const (loopPoint y)) :
    (relativeSides A).ι ≫ u ▷ Δ[1] ≫ loopEval y = SSet.const y := by
  rw [← comp_const (relativeSides A).ι y, relativeSides_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [ι₀_loopEval, comp_const]
  · rw [ι₁_loopEval, comp_const]
  · rw [← Category.assoc, ← comp_whiskerRight, hu, const_loopEval, comp_const]

end HigherToposTheory.WielandTower
