module

public import HigherToposTheory.Chapter7.WielandRealizeAdd
public import HigherToposTheory.Chapter7.WielandRealizeGenerator

/-!
# A two-generator control for HTT Warning 7.2.2.31

Shifting the two degree-three generators by one gives degree-two classes
and degree-one loop coefficients. The same sum of projections detects
the first coordinate alone and cancels two equal nonzero inputs.
-/

public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower.RealizationControl

open WielandUnstableSquares.TensorResolution ClassifyingSteenrod

private abbrev degree (_ : Bool) : ℕ := 3
private abbrev shifted (i : Bool) := degree i - 1
private def total := emAdd (gemProjection shifted false) (gemProjection shifted true)

private def classes (b : ZMod 2) : PositiveTuple shifted :=
  fun i => ⟨if i then b else 1, by intro h0; exact False.elim (Nat.succ_ne_zero _ h0)⟩

private def loops (b : ZMod 2) : LoopTuple degree 1 :=
  fun i => ⟨if i then b else 1, by intro h0; exact False.elim (Nat.succ_ne_zero _ h0)⟩

private def action (b c : ZMod 2) : Prop :=
  evalAlt (((cyclicMapEquiv shifted).symm (classes b)).map ≫ total) = c ∧
    RelCylinder (loopSides b2) (tupleLoop degree 1 (loops b) ≫ total)
      (cyclicLoopCoordinate 2 ⟨c, by intro h0; exact False.elim (Nat.succ_ne_zero _ h0)⟩)

private theorem action_of_sum (b c : ZMod 2) (h : 1 + b = c) : action b c := by
  have hr : Realizes degree 1 3 (freeGen degree false + freeGen degree true) total :=
    (realizes_gen degree 1 false).add (realizes_gen degree 1 true)
  constructor
  · refine (hr.coeff (classes b)).trans ?_
    rw [opValue_add]
    simp only [opValue, tupleHomEquiv_gen, Equiv.symm_apply_apply]
    exact h
  · have he : loopValue degree 1 3 (freeGen degree false + freeGen degree true) (loops b) =
        ⟨c, by intro h0; exact False.elim (Nat.succ_ne_zero _ h0)⟩ := by
      apply Subtype.ext
      rw [loopValue_add]
      simp only [loopValue, opValue, tupleHomEquiv_gen, Equiv.symm_apply_apply]
      exact h
    have hl := hr.loops (loops b)
    rw [he] at hl
    exact hl

-- The tuple (1, 0) gives coefficient one on both classes and loops.
example : action 0 1 := action_of_sum 0 1 (by decide)

-- The tuple (1, 1) cancels on both classes and loops.
example : action 1 0 := action_of_sum 1 0 (by decide)

end HigherToposTheory.WielandTower.RealizationControl
