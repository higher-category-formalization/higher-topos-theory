module

public import HigherToposTheory.Chapter7.WielandCyclicLoops
public import HigherToposTheory.Chapter7.WielandDoubleCoefficient
public import HigherToposTheory.Chapter7.WielandLoopUnitProduct

/-!
# Evaluating the loop unit on cyclic loops

For HTT Warning 7.2.2.31, the loop unit sends each cyclic loop to the chosen
double loop coordinatewise, before passage to pointed homotopy classes.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

private theorem loopUnitCoordinate_double (m : ℕ)
    (a : {z : ZMod 2 // m - 1 - 1 = 0 → z = 0}) :
    cyclicLoopCoordinate (m - 1) a ▷ Δ[1] ≫ loopUnitCoordinate m =
      doubleLoopCoordinate m a := by
  cases m with
  | zero => rfl
  | succ n =>
    exact (comp_loopCoboundary (cyclicLoopCoordinate n a) (𝟙 (EM n))).trans
      (congrArg loopCoboundary (Category.comp_id (cyclicLoopCoordinate n a)))

/-- Evaluating both loop parameters realizes the twice-shifted coefficient,
including the degrees where subtraction truncates. -/
theorem loopUnit_double_eval {ι : Type} (d : ι → ℕ)
    (a : PositiveTuple (fun i => d i - 1 - 1)) (i : ι) :
    let u := (cyclicLoopMap (fun j => d j - 1) a).map ▷ Δ[1] ≫
      loopEval (gemPoint (fun j => d j - 1)) ≫ loopUnit d
    u ▷ Δ[1] ≫ loopEval (gemPoint d) ≫ gemProjection d i =
      doubleLoopCoordinate (d i) (a i) := by
  dsimp only
  rw [← Category.assoc _ _ (loopUnit d), cyclicLoopMap_eval, comp_whiskerRight_assoc,
    loopUnit_eval,
    ← comp_whiskerRight_assoc, gemLift_projection]
  exact loopUnitCoordinate_double (d i) (a i)

end HigherToposTheory.WielandTower
