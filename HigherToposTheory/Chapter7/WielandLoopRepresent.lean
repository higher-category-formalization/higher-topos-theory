module

public import HigherToposTheory.Chapter7.WielandLoopMap

/-!
# Representing cylinders by maps into the loop fiber

In the tower argument for HTT Warning 7.2.2.31, fixing both ends of a cylinder
gives a family of based loops. Fixing the cylinder over a chosen vertex makes
this family pointed.
-/

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} (y : Y _⦋0⦌) (H : X ⊗ Δ[1] ⟶ Y)
  (h₀ : ι₀ ≫ H = SSet.const y) (h₁ : ι₁ ≫ H = SSet.const y)

/-- Curry a cylinder whose two ends are constant at the same vertex. -/
noncomputable def loopOfCylinder : X ⟶ loopFiber y :=
  fiberLift (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y)
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (curry ((β_ _ _).hom ≫ H))
    (by rw [curry_pathStart, comp_const, h₀]) (by rw [curry_pathEnd, h₁])

@[simp]
theorem loopOfCylinder_eval :
    loopOfCylinder y H h₀ h₁ ▷ Δ[1] ≫ loopEval y = H := by
  rw [loopEval, ← uncPath_comp, loopOfCylinder, fiberLift_path, uncPath_curry]

/-- Evaluation determines a family of based loops. -/
theorem loopOfCylinder_ext {f g : X ⟶ loopFiber y}
    (h : f ▷ Δ[1] ≫ loopEval y = g ▷ Δ[1] ≫ loopEval y) : f = g := by
  apply fiber_ext (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [← curry_uncPath (f ≫ _), ← curry_uncPath (g ≫ _), uncPath_comp, uncPath_comp]
    rw [loopEval] at h
    rw [h]

/-- A stationary restriction over the basepoint represents the constant loop there. -/
theorem loopOfCylinder_point (x : X _⦋0⦌)
    (hx : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ H = SSet.const y) :
    (loopOfCylinder y H h₀ h₁).app _ x = loopPoint y := by
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, ← const_comp]
  apply loopOfCylinder_ext y
  rw [comp_whiskerRight, Category.assoc, loopOfCylinder_eval, loopEval, ← uncPath_comp,
    const_comp, loopPoint, fiberPath_fiberPoint, uncPath_const]
  exact (congrArg (snd (Δ[0] : SSet.{0}) Δ[1] ≫ ·) hx).trans (comp_const _ _)

end HigherToposTheory.WielandTower
