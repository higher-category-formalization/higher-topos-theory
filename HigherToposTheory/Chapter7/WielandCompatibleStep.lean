module

public import HigherToposTheory.Chapter7.WielandLiftLink

/-!
# Iterating compatible attachments in the Wieland tower

The local hypothesis supplies a realized pair only at compatible stages.
Each pair gives a link whose target is again compatible.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CompatibleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- At each compatible stage, the upper representative admits a realization
whose unit descent agrees with a lower matrix for the next differential. -/
@[expose] def HasPairs (M : UnstableModule) (t : ℕ) : Prop :=
  ∀ s (A : GeometricStage M t s), StageCompatible M s t A.x A.f A.point →
    ∃ (g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t)))
      (r : gem (generatorDegree M (s + 1) (s + t + 1)) ⟶
        gem (generatorDegree M (s + 2) (s + t + 1))),
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t + 1)
        (kernelVectors M (s + 1)) r ∧
      LiftedStage.RealizedPair (coverDegrees M (s + 1)) (syzygy M (s + 2)) (s + t)
        A.x A.f A.point g r

/-- A realized pair at a compatible stage gives a link to another compatible stage. -/
theorem HasPairs.step {M : UnstableModule} {t : ℕ} (h : HasPairs M t)
    (s : ℕ) (A : GeometricStage M t s) (ha : StageCompatible M s t A.x A.f A.point) :
    ∃ B : GeometricStage M t (s + 1), Nonempty (StageLink A B) ∧
      StageCompatible M (s + 1) t B.x B.f B.point := by
  obtain ⟨g, r, hr, H⟩ := h s A ha
  exact LiftedStage.exists_compatible_link A hr H

end HigherToposTheory.WielandTower.CompatibleTower
