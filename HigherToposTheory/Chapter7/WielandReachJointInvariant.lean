module

public import HigherToposTheory.Chapter7.WielandReachJointSequence
public import HigherToposTheory.Chapter7.WielandReachJointUniversal
import all HigherToposTheory.Chapter7.WielandReachJointSequence

/-!
# Invariants of reachable comparisons in the Wieland tower

For HTT Warning 7.2.2.31, an invariant preserved by comparison links
restricts the local generation test to stages satisfying that invariant.
-/

public section

namespace HigherToposTheory.WielandTower.ReachJoint

open JointTower WielandUnstableSquares WielandUnstableSquares.TensorResolution
open CategoryTheory SSet Simplicial

variable {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- A local step on each comparison satisfying a preserved invariant suffices
to continue from the chosen initial comparison. -/
theorem canContinue_of_invariant (U : Compared M t z 0)
    (P : ∀ s, Compared M t z s → Prop) (hu : P 0 U)
    (closed : ∀ s (V : Compared M t z s) (W : Compared M t z (s + 1))
      (L : StageLink V.A W.A), P s V → Follows V W L → P (s + 1) W)
    (extend : ∀ s (V : Compared M t z s), P s V → LocalStep V) :
    CanContinue U := by
  intro s V h
  apply extend s V
  induction h with
  | start => exact hu
  | step _ hf ih => exact closed _ _ _ _ ih hf

/-- Universal joint generation supplies the local test from any starting comparison. -/
theorem canContinue_of_joint (U : Compared M t z 0) (hg : JointGeneration M t z) :
    CanContinue U :=
  canContinue_of_invariant U (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ => trivial) (fun _ V _ => local_of_joint V hg)

end HigherToposTheory.WielandTower.ReachJoint
