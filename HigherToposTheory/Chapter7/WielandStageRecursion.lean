module

public import HigherToposTheory.Chapter7.WielandGeometricStage

/-!
# Choosing the geometric stages of the Wieland tower

For the Sullivan argument in HTT Warning 7.2.2.31, the first attachment is
given separately. Only admissible stages at positive indices need extensions.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Extend a prescribed first link to a sequence by choosing successors
among the stages satisfying `P`. -/
theorem exists_stage_sequence {M : UnstableModule} {t : ℕ}
    (A : GeometricStage M t 0) (B : GeometricStage M t 1) (L : StageLink A B)
    (P : ∀ s, GeometricStage M t s → Prop) (hb : P 1 B)
    (step : ∀ s, 0 < s → ∀ U, P s U → ∃ V, Nonempty (StageLink U V) ∧ P (s + 1) V) :
    ∃ S : ∀ s, GeometricStage M t s, S 0 = A ∧ S 1 = B ∧
      Nonempty (∀ s, StageLink (S s) (S (s + 1))) := by
  let Good (n : ℕ) := {U : GeometricStage M t (n + 1) // P (n + 1) U}
  have extend (n : ℕ) (U : Good n) : ∃ V : Good (n + 1), Nonempty (StageLink U.val V.val) := by
    obtain ⟨V, hL, hV⟩ := step (n + 1) (Nat.succ_pos n) U.val U.property
    exact ⟨⟨V, hV⟩, hL⟩
  let tail : ∀ n, Good n := Nat.rec (motive := Good) ⟨B, hb⟩
    (fun n U => (extend n U).choose)
  let S : ∀ s, GeometricStage M t s := fun s =>
    Nat.casesOn (motive := GeometricStage M t) s A (fun n => (tail n).val)
  refine ⟨S, rfl, rfl, ⟨?_⟩⟩
  intro s
  cases s with
  | zero => exact L
  | succ n => exact Classical.choice (extend n (tail n)).choose_spec

end HigherToposTheory.WielandTower
