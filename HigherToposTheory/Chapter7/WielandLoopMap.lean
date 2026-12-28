module

public import HigherToposTheory.Chapter7.WielandLoopInclusion
public import HigherToposTheory.Chapter7.WielandPathCylinder
public import HigherToposTheory.Chapter7.WielandTowerRelative

/-!
# The loop map in the Wieland fiber sequence

For the tower argument of HTT Warning 7.2.2.31, postcomposition sends a based
loop to a based loop. After inclusion in the mapping path fiber, the resulting
map contracts relative to the constant loop, before taking homotopy classes.
-/

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- Evaluation of a based loop at the cylinder parameter. -/
noncomputable def loopEval : loopFiber x ⊗ Δ[1] ⟶ X :=
  uncPath (fiberPath (SSet.const x : Δ[0] ⟶ X) x (pathStart X) (pathEnd X))

private theorem loopEval_zero : ι₀ ≫ loopEval x = SSet.const x := by
  rw [loopEval, ι₀_uncPath, fiberPath_start, comp_const]

private theorem loopEval_one : ι₁ ≫ loopEval x = SSet.const x := by
  rw [loopEval, ι₁_uncPath, fiberPath_end]

private theorem loopEval_const :
    (SSet.const (loopPoint x) : Z ⟶ loopFiber x) ▷ Δ[1] ≫ loopEval x = SSet.const x := by
  rw [loopEval, ← uncPath_comp, const_comp, loopPoint, fiberPath_fiberPoint, uncPath_const]

/-- Postcompose a based loop with a pointed simplicial map. -/
noncomputable def loopMap : loopFiber x ⟶ loopFiber y :=
  fiberLift (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y)
    (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (curry ((β_ _ _).hom ≫ loopEval x ≫ f))
    (by rw [curry_pathStart, ← Category.assoc, loopEval_zero, const_comp, hf, comp_const])
    (by rw [curry_pathEnd, ← Category.assoc, loopEval_one, const_comp, hf])

@[simp]
theorem loopMap_point : (loopMap f x y hf).app _ (loopPoint x) = loopPoint y := by
  apply fiber_vertex_ext (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y)
  · change (SSet.const (stdSimplex.obj₀Equiv.symm 0) : loopFiber x ⟶ Δ[0]).app _
      (loopPoint x) = stdSimplex.obj₀Equiv.symm 0
    simp
  · change (curry ((β_ _ _).hom ≫ loopEval x ≫ f)).app _ (loopPoint x) = constantPath y
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, ← const_comp,
      ← curry_uncPath (_ ≫ curry _), uncPath_comp, uncPath_curry, ← Category.assoc _ (loopEval x) f,
      loopEval_const, const_comp, hf, curry_const]

end HigherToposTheory.WielandTower
