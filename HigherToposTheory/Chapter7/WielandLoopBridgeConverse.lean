module

public import HigherToposTheory.Chapter7.WielandLoopBridge
import HigherToposTheory.Chapter7.WielandFiberFibration
import HigherToposTheory.Chapter7.WielandLoopShuffle
import HigherToposTheory.Chapter7.WielandTowerClasses
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Evaluating a pointed homotopy of loops

For the tower argument in HTT Warning 7.2.2.31, equality of pointed loop
classes in a Kan target gives a single homotopy. Interchanging the loop
and homotopy parameters exhibits the relative cylinder needed to compare
the individual coordinates of a product of cocycle spaces.
-/

public section

open CategoryTheory MonoidalClosed Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌}

/-- Converse to `homotopyClass_eq_of_loopSides` for a Kan target. -/
theorem loopSides_of_homotopyClass_eq [Y.KanComplex] (f g : PMap x (loopPoint y))
    (h : f.homotopyClass = g.homotopyClass) :
    RelCylinder (loopSides x) (f.map ▷ Δ[1] ≫ loopEval y)
      (g.map ▷ Δ[1] ≫ loopEval y) := by
  have : KanComplex (Δ[0] : SSet.{0}) := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (loopFiber y).KanComplex := fiberOf_kanComplex (SSet.const y : Δ[0] ⟶ Y) y
  obtain ⟨H, h₀, h₁, hx⟩ := (relCylinder_ofSimplex_iff x _ _).mp
    ((RelCylinder.iff_homotopy f g).mpr (homotopy_of_class_eq f g h))
  have hf : f.map.app _ x = loopPoint y := by
    simpa using f.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)
  rw [hf] at hx
  refine ⟨loopShuffle X ≫ H ▷ Δ[1] ≫ loopEval y, ?_, ?_, ?_⟩
  · rw [← h₀, comp_whiskerRight, Category.assoc]
    rfl
  · rw [← h₁, comp_whiskerRight, Category.assoc]
    rfl
  rw [(isLoopAt_iff x y _).mp (isLoopAt_loopEval x y f), comp_const]
  -- Curry in the homotopy parameter to test stationarity on the three branches.
  let T := loopShuffle X ≫ H ▷ Δ[1] ≫ loopEval y
  let p : X ⊗ Δ[1] ⟶ paths Y := curry ((β_ _ _).hom ≫ T)
  have hp : uncPath p = T := uncPath_curry T
  suffices e : (loopSides x).ι ≫ p = SSet.const (constantPath y) by
    change (loopSides x).ι ▷ Δ[1] ≫ T = _
    rw [← hp, ← uncPath_comp, e, uncPath_const]
  apply (isLoopAt_iff x (constantPath y) p).mp
  have branch {Z : SSet.{0}} (i : Z ⟶ X ⊗ Δ[1])
      (hi : i ▷ Δ[1] ≫ T = SSet.const y) :
      i ≫ p = SSet.const (constantPath y) := by
    rw [← curry_uncPath (i ≫ p), uncPath_comp, hp, hi, curry_const]
  refine ⟨branch ι₀ (ι₀_loopEval y H), branch ι₁ (ι₁_loopEval y H), branch _ ?_⟩
  change (β_ Δ[1] Δ[1]).hom ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ▷ Δ[1] ≫
    H ▷ Δ[1] ≫ loopEval y = _
  rw [← Category.assoc _ (H ▷ Δ[1]), ← comp_whiskerRight, hx, const_loopEval, comp_const]

end HigherToposTheory.WielandTower
