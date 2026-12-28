module

public import HigherToposTheory.Chapter7.WielandFiberEquations
public import HigherToposTheory.Chapter7.WielandFiberPoint

/-!
# Based loops in the Wieland mapping path fiber

After relative lifting makes the projection of a pointed map strictly constant,
its path coordinate gives a pointed map to the loop fiber. This step of the
exactness argument for HTT Warning 7.2.2.31 needs no Kan hypothesis.
-/

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- The mapping path fiber of the basepoint of `Y` over itself. -/
noncomputable abbrev loopFiber : SSet.{0} :=
  fiberOf (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y)

/-- The constant loop at `y`. -/
noncomputable def loopPoint : (loopFiber y) _⦋0⦌ :=
  fiberPoint (SSet.const y : Δ[0] ⟶ Y) (SSet.stdSimplex.obj₀Equiv.symm 0) y
    (by simp)

/-- Pair each loop at `y` with the fixed vertex `x` over `y`. -/
noncomputable def loopInclusion : loopFiber y ⟶ fiberOf f y (pathStart Y) (pathEnd Y) :=
  fiberLift f y _ _ (SSet.const x)
    (fiberPath (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y))
    (by rw [fiberPath_start, SSet.comp_const, SSet.const_comp, hf])
    (fiberPath_end _ _ _ _)

@[simp]
theorem loopInclusion_proj :
    loopInclusion f x y hf ≫ fiberProj f y (pathStart Y) (pathEnd Y) = SSet.const x :=
  fiberLift_proj _ _ _ _ _ _ _ _

@[simp]
theorem loopInclusion_path :
    loopInclusion f x y hf ≫ fiberPath f y (pathStart Y) (pathEnd Y) =
      fiberPath (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y) :=
  fiberLift_path _ _ _ _ _ _ _ _

@[simp]
theorem loopInclusion_point :
    (loopInclusion f x y hf).app _ (loopPoint y) = fiberPoint f x y hf := by
  apply fiber_vertex_ext f y (pathStart Y) (pathEnd Y)
  · rw [fiberProj_fiberPoint]
    change (SSet.const x : loopFiber y ⟶ X).app _ (loopPoint y) = x
    simp
  · rw [fiberPath_fiberPoint]
    rfl

/-- A pointed map with projection strictly constant at `x` factors through
the loop inclusion by a pointed map retaining its path coordinate. -/
theorem exists_loop_factor (z : Z _⦋0⦌) (g : Z ⟶ fiberOf f y (pathStart Y) (pathEnd Y))
    (hg : g.app _ z = fiberPoint f x y hf)
    (hp : g ≫ fiberProj f y (pathStart Y) (pathEnd Y) = SSet.const x) :
    ∃ b : Z ⟶ loopFiber y, b.app _ z = loopPoint y ∧ b ≫ loopInclusion f x y hf = g := by
  let b := fiberLift (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (g ≫ fiberPath f y (pathStart Y) (pathEnd Y))
    (by rw [Category.assoc, fiberPath_start, ← Category.assoc, hp, SSet.const_comp, hf,
      SSet.comp_const])
    (by rw [Category.assoc, fiberPath_end, SSet.comp_const])
  refine ⟨b, ?_, ?_⟩
  · apply fiber_vertex_ext (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y)
    · rw [loopPoint, fiberProj_fiberPoint]
      change (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[0]).app _ z = _
      simp
    · change (fiberPath f y (pathStart Y) (pathEnd Y)).app _ (g.app _ z) = _
      rw [hg, fiberPath_fiberPoint, loopPoint, fiberPath_fiberPoint]
  · apply fiber_ext f y (pathStart Y) (pathEnd Y)
    · rw [Category.assoc, loopInclusion_proj, SSet.comp_const, hp]
    · rw [Category.assoc, loopInclusion_path]
      exact fiberLift_path _ _ _ _ _ _ _ _

end HigherToposTheory.WielandTower
