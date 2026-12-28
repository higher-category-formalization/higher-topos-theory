module

public import HigherToposTheory.Chapter7.WielandGeometricStage

/-!
# Preserving the first two links of the Wieland tower

In the Sullivan argument for HTT Warning 7.2.2.31, the first obstruction
calculation supplies the second link. The invariant for further extensions
only needs to hold from its target onward.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Extend two specified links, retaining their projections and the invariant
at every stage from index two onward. -/
theorem exists_two_link_sequence {M : UnstableModule} {t : ℕ}
    {A : GeometricStage M t 0} {B : GeometricStage M t 1} {C : GeometricStage M t 2}
    (l : StageLink A B) (k : StageLink B C) (P : ∀ s, GeometricStage M t s → Prop)
    (hc : P 2 C)
    (step : ∀ s, 2 ≤ s → ∀ U, P s U → ∃ V, Nonempty (StageLink U V) ∧ P (s + 1) V) :
    ∃ (S : ∀ s, GeometricStage M t s) (L : ∀ s, StageLink (S s) (S (s + 1))),
      S 0 = A ∧ S 1 = B ∧ S 2 = C ∧ HEq (L 0) l ∧ HEq (L 1) k ∧
      ∀ s, 2 ≤ s → P s (S s) := by
  let Good (n : ℕ) := {U : GeometricStage M t (n + 2) // P (n + 2) U}
  have extend (n : ℕ) (U : Good n) : ∃ V : Good (n + 1), Nonempty (StageLink U.val V.val) := by
    obtain ⟨V, hL, hV⟩ := step (n + 2) (Nat.le_add_left 2 n) U.val U.property
    exact ⟨⟨V, hV⟩, hL⟩
  let tail : ∀ n, Good n := Nat.rec (motive := Good) ⟨C, hc⟩
    (fun n U => (extend n U).choose)
  let S : ∀ s, GeometricStage M t s
    | 0 => A
    | 1 => B
    | n + 2 => (tail n).val
  let L : ∀ s, StageLink (S s) (S (s + 1))
    | 0 => l
    | 1 => k
    | n + 2 => Classical.choice (extend n (tail n)).choose_spec
  refine ⟨S, L, rfl, rfl, rfl, HEq.rfl, HEq.rfl, ?_⟩
  rintro (_ | _ | n) h
  · contradiction
  · contradiction
  · exact (tail n).property

end HigherToposTheory.WielandTower
