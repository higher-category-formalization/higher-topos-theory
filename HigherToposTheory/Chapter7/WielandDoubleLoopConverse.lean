module

public import HigherToposTheory.Chapter7.WielandRelativeSides
public import HigherToposTheory.Chapter7.WielandLoopEvaluate
public import HigherToposTheory.Chapter7.WielandRelCylinder
import HigherToposTheory.Chapter7.WielandLoopShuffle
import HigherToposTheory.Chapter7.WielandPathCylinder

/-!
# Evaluating relative homotopies of loops

For the double-loop test in HTT Warning 7.2.2.31, changing a representative
relative to a subcomplex must preserve both loop endpoints and the entire
family of loops prescribed on that subcomplex.
-/

public section

open CategoryTheory MonoidalClosed Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} {y : Y _⦋0⦌}

/-- Evaluation carries a relative homotopy to one fixed on all three sides,
even when the prescribed loops on `A` are nonconstant. -/
theorem RelCylinder.loopEval {A : X.Subcomplex} {u v : X ⟶ loopFiber y}
    (h : RelCylinder A u v) :
    RelCylinder (relativeSides A) (u ▷ Δ[1] ≫ loopEval y) (v ▷ Δ[1] ≫ loopEval y) := by
  obtain ⟨H, h₀, h₁, hA⟩ := h
  let T := loopShuffle X ≫ H ▷ Δ[1] ≫ WielandTower.loopEval y
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [← h₀, comp_whiskerRight, Category.assoc]
    rfl
  · rw [← h₁, comp_whiskerRight, Category.assoc]
    rfl
  -- Compare the shuffled cylinder with the stationary one as families of paths.
  let U := fst (X ⊗ Δ[1]) (Δ[1] : SSet.{0}) ≫ u ▷ Δ[1] ≫ WielandTower.loopEval y
  let p : X ⊗ Δ[1] ⟶ paths Y := curry ((β_ _ _).hom ≫ T)
  let q : X ⊗ Δ[1] ⟶ paths Y := curry ((β_ _ _).hom ≫ U)
  have hp : uncPath p = T := uncPath_curry T
  have hq : uncPath q = U := uncPath_curry U
  suffices e : (relativeSides A).ι ≫ p = (relativeSides A).ι ≫ q by
    have eq := congrArg uncPath e
    rw [uncPath_comp, uncPath_comp, hp, hq] at eq
    simpa only [U, whiskerRight_fst_assoc] using eq
  have branch {Z : SSet.{0}} (i : Z ⟶ X ⊗ Δ[1])
      (hi : i ▷ Δ[1] ≫ T = fst _ _ ≫ i ≫ u ▷ Δ[1] ≫ WielandTower.loopEval y) :
      i ≫ p = i ≫ q := by
    rw [← curry_uncPath (i ≫ p), ← curry_uncPath (i ≫ q), uncPath_comp,
      uncPath_comp, hp, hq, hi]
    simp only [U, whiskerRight_fst_assoc]
  apply (relativeSides_eq_iff A p q).mpr
  refine ⟨branch ι₀ ?_, branch ι₁ ?_, branch _ ?_⟩
  · rw [ι₀_loopEval, comp_const]
    exact ι₀_loopEval y H
  · rw [ι₁_loopEval, comp_const]
    exact ι₁_loopEval y H
  unfold T
  rw [← Category.assoc, loopShuffle_naturality, Category.assoc,
    ← Category.assoc _ (H ▷ Δ[1]), ← comp_whiskerRight, hA,
    comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  rfl

end HigherToposTheory.WielandTower
