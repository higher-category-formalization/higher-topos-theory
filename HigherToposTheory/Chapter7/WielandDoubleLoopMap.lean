module

public import HigherToposTheory.Chapter7.CyclicNerveCohomology
public import HigherToposTheory.Chapter7.WielandLoopEvaluate
public import HigherToposTheory.Chapter7.WielandLoopRepresent
public import HigherToposTheory.Chapter7.WielandRelativeSides

/-!
# Currying a double loop on the cyclic nerve

For HTT Warning 7.2.2.31, currying the second interval must preserve all
three sides of the first loop.
-/

public section

open CategoryTheory Simplicial MonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- A cylinder constant on the relative sides represents a family of based
loops that is itself constant on the sides of the first cylinder. -/
theorem exists_doubleLoopMap {Y : SSet.{0}} (y : Y _⦋0⦌)
    (H : (B2 ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y)
    (h : (relativeSides (loopSides b2)).ι ≫ H = SSet.const y) :
    ∃ u : B2 ⊗ Δ[1] ⟶ loopFiber y,
      (loopSides b2).ι ≫ u = SSet.const (loopPoint y) ∧
      u ▷ Δ[1] ≫ loopEval y = H := by
  have hs := (relativeSides_eq_iff (loopSides b2) H (SSet.const y)).mp
    (by rw [h, comp_const])
  simp only [comp_const] at hs
  obtain ⟨h₀, h₁, hA⟩ := hs
  refine ⟨loopOfCylinder y H h₀ h₁, ?_, loopOfCylinder_eval y H h₀ h₁⟩
  apply loopOfCylinder_ext y
  rw [comp_whiskerRight_assoc, loopOfCylinder_eval, const_loopEval, hA]

end HigherToposTheory.WielandTower
