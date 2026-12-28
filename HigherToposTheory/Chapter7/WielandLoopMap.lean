module

public import HigherToposTheory.Chapter7.WielandLoopInclusion
public import HigherToposTheory.Chapter7.WielandPathCylinder
public import HigherToposTheory.Chapter7.WielandTowerRelative
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter6.ColimitTransformations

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

open ColimitTransformation (lift_const_zero_intervalMax lift_const_one_intervalMax
  lift_intervalMax_const_zero lift_intervalMax_const_one)

/-- Reparametrize the path by the part of the interval still to traverse. -/
private noncomputable def remaining (Z : SSet.{0}) : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMax)

private theorem remaining_start : ι₀ ≫ remaining Z = 𝟙 _ := by
  change lift (fst Z Δ[1]) (lift (snd Z Δ[1]) (SSet.const (ColimitTransformation.iv 0)) ≫
    intervalMax) = _
  rw [lift_intervalMax_const_zero]
  rfl

private theorem remaining_end : ι₁ ≫ remaining Z = fst _ _ ≫ ι₁ := by
  change lift (fst Z Δ[1]) (lift (snd Z Δ[1]) (SSet.const (ColimitTransformation.iv 1)) ≫
    intervalMax) = _
  rw [lift_intervalMax_const_one]
  rfl

private theorem remaining_zero : (ι₀ (X := Z)) ▷ Δ[1] ≫ remaining Z = 𝟙 _ := by
  change lift (fst Z Δ[1]) (lift (SSet.const (ColimitTransformation.iv 0)) (snd Z Δ[1]) ≫
    intervalMax) = _
  rw [lift_const_zero_intervalMax]
  rfl

private theorem remaining_one : (ι₁ (X := Z)) ▷ Δ[1] ≫ remaining Z = fst _ _ ≫ ι₁ := by
  change lift (fst Z Δ[1]) (lift (SSet.const (ColimitTransformation.iv 1)) (snd Z Δ[1]) ≫
    intervalMax) = _
  rw [lift_const_one_intervalMax]
  rfl

/-- Move along the input loop γ, retaining the path s ↦ f(γ(max(t,s))) at time t.
The constant loop stays fixed throughout this contraction. -/
theorem loopMap_loopInclusion_rel :
    Rel (.ofSimplex (loopPoint x)) (loopMap f x y hf ≫ loopInclusion f x y hf)
      (SSet.const (fiberPoint f x y hf)) := by
  let H := remaining (loopFiber x) ≫ loopEval x ≫ f
  let p : loopFiber x ⊗ Δ[1] ⟶ paths Y := curry ((β_ _ _).hom ≫ H)
  have hp : uncPath p = remaining (loopFiber x) ≫ loopEval x ≫ f := uncPath_curry H
  have h₀ : p ≫ pathStart Y = loopEval x ≫ f := by
    rw [← ι₀_uncPath, hp, ← Category.assoc, remaining_start, Category.id_comp]
  have h₁ : p ≫ pathEnd Y = SSet.const y := by
    rw [← ι₁_uncPath, hp, ← Category.assoc, remaining_end, Category.assoc,
      ← Category.assoc ι₁, loopEval_one, const_comp, hf, comp_const]
  refine ⟨fiberLift f y _ _ (loopEval x) p h₀ h₁, ?_, ?_, ?_⟩
  · apply fiber_ext f y (pathStart Y) (pathEnd Y)
    · rw [Category.assoc, fiberLift_proj, loopEval_zero, Category.assoc,
        loopInclusion_proj, comp_const]
    · rw [Category.assoc, fiberLift_path, Category.assoc, loopInclusion_path, loopMap,
        fiberLift_path, ← curry_uncPath (ι₀ ≫ p), uncPath_comp, hp,
        ← Category.assoc _ (remaining _), remaining_zero, Category.id_comp]
  · apply fiber_ext f y (pathStart Y) (pathEnd Y)
    · rw [Category.assoc, fiberLift_proj, loopEval_one, const_comp, fiberProj_fiberPoint]
    · rw [Category.assoc, fiberLift_path, const_comp, fiberPath_fiberPoint,
        ← curry_uncPath (ι₁ ≫ p), uncPath_comp, hp, ← Category.assoc _ (remaining _),
        remaining_one, Category.assoc (fst _ _), ← Category.assoc ι₁, loopEval_one,
        const_comp, hf, comp_const, curry_const]
  · rw [comp_const, comp_const, Subcomplex.ofSimplex_ι]
    apply fiber_ext f y (pathStart Y) (pathEnd Y)
    · rw [Category.assoc, fiberLift_proj, loopEval_const, const_comp, fiberProj_fiberPoint]
    · rw [Category.assoc, fiberLift_path, const_comp, fiberPath_fiberPoint,
        ← curry_uncPath (_ ≫ p), uncPath_comp, hp]
      have nat {Z : SSet.{0}} (a : Z ⟶ loopFiber x) :
          (a ▷ Δ[1]) ▷ Δ[1] ≫ remaining _ = remaining Z ≫ a ▷ Δ[1] := rfl
      rw [← Category.assoc _ (remaining _), nat, Category.assoc (remaining _),
        ← Category.assoc _ (loopEval x), loopEval_const, const_comp, hf, comp_const, curry_const]

end HigherToposTheory.WielandTower
