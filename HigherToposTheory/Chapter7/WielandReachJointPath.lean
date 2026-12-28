module

public import HigherToposTheory.Chapter7.WielandJointTowerData

/-!
# Reachable comparisons in the Wieland tower

For the Sullivan argument in HTT Warning 7.2.2.31, a local extension test
need only cover comparisons reached from the chosen initial comparison.
-/

public section

namespace HigherToposTheory.WielandTower.ReachJoint

open JointTower WielandUnstableSquares WielandUnstableSquares.TensorResolution
open CategoryTheory SSet Simplicial

variable {M : UnstableModule} {t s : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- A finite chain of links preserving the comparison from the fixed pointed source. -/
inductive Reach (U : Compared M t z 0) : (s : ℕ) → Compared M t z s → Prop
  | start : Reach U 0 U
  | step {s : ℕ} {V : Compared M t z s} {W : Compared M t z (s + 1)}
      (h : Reach U s V) {l : StageLink V.A W.A} (hf : Follows V W l) : Reach U (s + 1) W

variable {U : Compared M t z 0}

/-- The only reachable comparison at stage zero is the chosen one. -/
theorem Reach.at_zero {V : Compared M t z 0} (h : Reach U 0 V) : V = U := by
  cases h
  rfl

/-- A reachable successor has a reachable predecessor with a witnessing link. -/
theorem Reach.succ_iff {W : Compared M t z (s + 1)} :
    Reach U (s + 1) W ↔
      ∃ V : Compared M t z s, Reach U s V ∧ ∃ l : StageLink V.A W.A, Follows V W l := by
  constructor
  · intro h
    cases h with
    | step hv hf => exact ⟨_, hv, _, hf⟩
  · rintro ⟨V, h, l, hf⟩
    exact h.step hf

end HigherToposTheory.WielandTower.ReachJoint
