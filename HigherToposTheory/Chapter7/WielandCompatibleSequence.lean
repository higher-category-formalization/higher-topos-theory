module

public import HigherToposTheory.Chapter7.WielandGeometricStage
public import HigherToposTheory.Chapter7.WielandStageCoordinates

/-!
# Compatible sequences of geometric stages

For the tower in the Sullivan argument of HTT Warning 7.2.2.31, keep the
compatibility witness at each stage so it can be used again in the limit argument.
-/

public section

namespace HigherToposTheory.WielandTower.CompatibleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution CategoryTheory SSet Simplicial

/-- Iterate local extensions from a compatible stage at index zero. -/
theorem exists_sequence {M : UnstableModule} {t : ℕ} (A : GeometricStage M t 0)
    (ha : StageCompatible M 0 t A.x A.f A.point)
    (step : ∀ s (U : GeometricStage M t s), StageCompatible M s t U.x U.f U.point →
      ∃ V : GeometricStage M t (s + 1), Nonempty (StageLink U V) ∧
        StageCompatible M (s + 1) t V.x V.f V.point) :
    ∃ (S : ∀ s, GeometricStage M t s) (_ : ∀ s, StageLink (S s) (S (s + 1))),
      S 0 = A ∧ ∀ s, StageCompatible M s t (S s).x (S s).f (S s).point := by
  let Good (s : ℕ) := {U : GeometricStage M t s // StageCompatible M s t U.x U.f U.point}
  have extend (s : ℕ) (U : Good s) : ∃ V : Good (s + 1), Nonempty (StageLink U.val V.val) := by
    obtain ⟨V, hL, hV⟩ := step s U.val U.property
    exact ⟨⟨V, hV⟩, hL⟩
  let S : ∀ s, Good s := Nat.rec (motive := Good) ⟨A, ha⟩ (fun s U => (extend s U).choose)
  exact ⟨fun s => (S s).val, fun s => Classical.choice (extend s (S s)).choose_spec,
    rfl, fun s => (S s).property⟩

end HigherToposTheory.WielandTower.CompatibleTower
