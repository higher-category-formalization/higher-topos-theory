module

public import HigherToposTheory.Chapter7.WielandReachJointPath
public import HigherToposTheory.Chapter7.WielandReachJointLocal

/-!
# Iterating reachable comparisons in the Wieland tower

For HTT Warning 7.2.2.31, it suffices to supply a local step at each comparison
reachable from the chosen initial comparison.
-/

public section

namespace HigherToposTheory.WielandTower.ReachJoint

open WielandUnstableSquares WielandUnstableSquares.TensorResolution CategoryTheory SSet Simplicial
open JointTower

variable {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- Every comparison reached from `U` admits a generating lift. -/
def CanContinue (U : Compared M t z 0) : Prop :=
  ∀ s (V : Compared M t z s), Reach U s V → LocalStep V

/-- Iterate local steps from `U`, retaining the link witnessing each transition. -/
theorem exists_reachable (U : Compared M t z 0) (h : CanContinue U) :
    ∃ (S : ∀ s, Compared M t z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A),
      S 0 = U ∧ ∀ s, Follows (S s) (S (s + 1)) (L s) := by
  let R (s : ℕ) := {V : Compared M t z s // Reach U s V}
  have step (s : ℕ) (V : R s) :
      ∃ W : R (s + 1), ∃ l : StageLink V.val.A W.val.A, Follows V.val W.val l := by
    obtain ⟨W, l, hf⟩ := (h s V.val V.property).extend
    exact ⟨⟨W, V.property.step hf⟩, l, hf⟩
  let S : ∀ s, R s :=
    Nat.rec (motive := R) ⟨U, Reach.start⟩ (fun s V => (step s V).choose)
  exact ⟨fun s => (S s).val, fun s => (step s (S s)).choose_spec.choose, rfl,
    fun s => (step s (S s)).choose_spec.choose_spec⟩

end HigherToposTheory.WielandTower.ReachJoint
