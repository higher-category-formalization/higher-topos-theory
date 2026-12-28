module

public import HigherToposTheory.Chapter7.WielandJointTowerData

/-!
# Iterating comparisons in the Wieland tower

For the Sullivan argument in HTT Warning 7.2.2.31, each transition must
preserve the comparison from the same pointed simplicial set.
-/

public section

namespace HigherToposTheory.WielandTower.JointTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution CategoryTheory SSet Simplicial

/-- Every compared stage admits a successor along a link preserving its comparison. -/
def Extends (M : UnstableModule) (t : ℕ) {Z : SSet.{0}} (z : Z _⦋0⦌) : Prop :=
  ∀ s (U : Compared M t z s), ∃ V : Compared M t z (s + 1),
    ∃ l : StageLink U.A V.A, Follows U V l

/-- Iterate from the prescribed comparison, retaining the witnessing link at each step. -/
theorem exists_sequence {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}
    (U : Compared M t z 0) (h : Extends M t z) :
    ∃ (S : ∀ s, Compared M t z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A),
      S 0 = U ∧ ∀ s, Follows (S s) (S (s + 1)) (L s) := by
  let S : ∀ s, Compared M t z s :=
    Nat.rec (motive := Compared M t z) U (fun s V => (h s V).choose)
  exact ⟨S, fun s => (h s (S s)).choose_spec.choose, rfl,
    fun s => (h s (S s)).choose_spec.choose_spec⟩

end HigherToposTheory.WielandTower.JointTower
