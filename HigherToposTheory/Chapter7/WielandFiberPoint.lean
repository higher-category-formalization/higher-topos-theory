module

public import HigherToposTheory.Chapter7.WielandMappingFiber
public import HigherToposTheory.Chapter7.WielandPathEndpoints

/-!
# The basepoint of a mapping path fiber

For the pointed exactness argument in HTT Warning 7.2.2.31, a pointed map
gives a vertex of its mapping path fiber by pairing the source basepoint
with the constant path at the target basepoint.
-/

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}}

/-- The vertex of the path space represented by the constant interval at `y`. -/
noncomputable def constantPath (y : Y _⦋0⦌) : (paths Y) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (SSet.const y : Δ[1] ⊗ Δ[0] ⟶ Y))

/-- A constant homotopy at `y` classifies the constant family of paths at `y`. -/
theorem curry_const (y : Y _⦋0⦌) :
    curry ((β_ _ _).hom ≫ (SSet.const y : Z ⊗ Δ[1] ⟶ Y)) =
      SSet.const (constantPath y) := by
  let a : Z ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [← SSet.comp_const a (constantPath y), ← SSet.yonedaEquiv_symm_zero]
  unfold constantPath
  rw [Equiv.symm_apply_apply, ← curry_natural_left, SSet.comp_const, SSet.comp_const]

@[simp]
theorem pathStart_constantPath (y : Y _⦋0⦌) :
    (pathStart Y).app _ (constantPath y) = y := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
    ← curry_const, curry_pathStart, SSet.comp_const]

@[simp]
theorem pathEnd_constantPath (y : Y _⦋0⦌) :
    (pathEnd Y).app _ (constantPath y) = y := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
    ← curry_const, curry_pathEnd, SSet.comp_const]

variable (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- The canonical basepoint of the mapping path fiber of a pointed map. -/
noncomputable def fiberPoint : (fiberOf f y (pathStart Y) (pathEnd Y)) _⦋0⦌ :=
  ⟨(x, constantPath y), (pathStart_constantPath y).trans hf.symm, by simp⟩

@[simp]
theorem fiberProj_fiberPoint :
    (fiberProj f y (pathStart Y) (pathEnd Y)).app _ (fiberPoint f x y hf) = x := rfl

@[simp]
theorem fiberPath_fiberPoint :
    (fiberPath f y (pathStart Y) (pathEnd Y)).app _ (fiberPoint f x y hf) =
      constantPath y := rfl

end HigherToposTheory.WielandTower
