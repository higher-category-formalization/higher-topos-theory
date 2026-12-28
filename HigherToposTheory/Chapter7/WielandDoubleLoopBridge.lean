module

public import HigherToposTheory.Chapter7.WielandLoopEvaluate
public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Chapter7.WielandRelativeSides
import HigherToposTheory.Chapter7.WielandLoopRepresent
import HigherToposTheory.Chapter7.WielandLoopShuffle

/-!
# Currying a relative homotopy of evaluated loops

For double-loop tests in HTT Warning 7.2.2.31, the fixed subcomplex can
itself be the union of the sides of a loop cylinder.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} {y : Y _⦋0⦌}

/-- Currying preserves the entire restriction to `A`, even when the family
of loops there is nonconstant. -/
theorem relCylinder_of_relativeSides (A : X.Subcomplex) (u v : X ⟶ loopFiber y)
    (h : RelCylinder (relativeSides A) (u ▷ Δ[1] ≫ loopEval y)
      (v ▷ Δ[1] ≫ loopEval y)) : RelCylinder A u v := by
  obtain ⟨T, h₀, h₁, hA⟩ := h
  have side {Z : SSet.{0}} (i : Z ⟶ X ⊗ Δ[1]) (hi : Subcomplex.range i ≤ relativeSides A) :
      i ▷ Δ[1] ≫ T = fst _ _ ≫ i ≫ u ▷ Δ[1] ≫ loopEval y := by
    rw [← Subcomplex.lift_ι i hi, comp_whiskerRight_assoc, hA, whiskerRight_fst_assoc,
      Category.assoc]
  have e₀ : ι₀ ≫ loopShuffle X ≫ T = SSet.const y := by
    change (ι₀ (X := X)) ▷ Δ[1] ≫ T = _
    rw [side _ (le_sup_left.trans le_sup_left), ι₀_loopEval, comp_const]
  have e₁ : ι₁ ≫ loopShuffle X ≫ T = SSet.const y := by
    change (ι₁ (X := X)) ▷ Δ[1] ≫ T = _
    rw [side _ (le_sup_right.trans le_sup_left), ι₁_loopEval, comp_const]
  refine ⟨loopOfCylinder y (loopShuffle X ≫ T) e₀ e₁, ?_, ?_, ?_⟩
  · apply loopOfCylinder_ext y
    rw [comp_whiskerRight_assoc, loopOfCylinder_eval]
    exact h₀
  · apply loopOfCylinder_ext y
    rw [comp_whiskerRight_assoc, loopOfCylinder_eval]
    exact h₁
  · apply loopOfCylinder_ext y
    rw [comp_whiskerRight_assoc, loopOfCylinder_eval, ← Category.assoc,
      loopShuffle_naturality, Category.assoc, side _ le_sup_right,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    rfl

end HigherToposTheory.WielandTower
