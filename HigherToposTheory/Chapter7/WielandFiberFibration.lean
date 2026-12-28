module

public import HigherToposTheory.Chapter7.WielandFiberEquations
public import HigherToposTheory.Chapter7.WielandPathFibration

/-!
# The mapping path fiber projection in the Wieland tower

For the Sullivan argument in HTT Warning 7.2.2.31, the projection must lift
relative homotopies in the preceding stage. It is the base change of endpoint
evaluation along the map sending a simplex to its image under `f` and the
constant simplex at `y`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} (f : X ⟶ Y) (y : Y _⦋0⦌)

private theorem fiber_isPullback {P : SSet.{0}} (e₀ e₁ : P ⟶ Y) :
    IsPullback (fiberPath f y e₀ e₁) (fiberProj f y e₀ e₁)
      (prod.lift e₀ e₁) (prod.lift f (SSet.const y)) := by
  apply IsPullback.mk'
  · apply prod.hom_ext <;> simp [fiberPath_start, fiberPath_end]
  · intro Z g h hb ha
    exact fiber_ext f y e₀ e₁ ha hb
  · intro Z b a h
    have h₀ : b ≫ e₀ = a ≫ f := by
      simpa using congrArg (· ≫ prod.fst) h
    have h₁ : b ≫ e₁ = SSet.const y := by
      simpa using congrArg (· ≫ prod.snd) h
    exact ⟨fiberLift f y e₀ e₁ a b h₀ h₁, rfl, rfl⟩

/-- The projection is a Kan fibration even when the preceding stage is not Kan. -/
theorem fiberProj_fibration [Y.KanComplex] :
    Fibration (fiberProj f y (pathStart Y) (pathEnd Y)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback
    (fiber_isPullback f y (pathStart Y) (pathEnd Y))
    ((fibration_iff _).mp (pathPair_fibration Y))

/-- Forming a mapping path fiber between Kan complexes preserves the Kan condition. -/
theorem fiberOf_kanComplex [X.KanComplex] [Y.KanComplex] :
    (fiberOf f y (pathStart Y) (pathEnd Y)).KanComplex := by
  have := fiberProj_fibration f y
  exact isFibrant_of_fibration (fiberProj f y (pathStart Y) (pathEnd Y))

end HigherToposTheory.WielandTower
