module
public import HigherToposTheory.Chapter7.WielandStageCoordinates
public import HigherToposTheory.Chapter7.WielandNextStageLink

/-!
# Extending a geometric stage with compatible coordinates

For the tower in HTT Warning 7.2.2.31, compatibility on the entire stage
gives the pointed nullhomotopy needed to form its successor.
-/

public section
open CategoryTheory SSet Simplicial
namespace HigherToposTheory.WielandTower
open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Extend a stage when its attachment respects addition and shifted squares. -/
theorem GeometricStage.exists_link_of_compatible {M : UnstableModule} {t s : ℕ} (A : GeometricStage M t s)
    (h : StageCompatible M s t A.x A.f A.point) :
    ∃ B : GeometricStage M t (s + 1), Nonempty (StageLink A B) := by
  obtain ⟨q, r, hq, hr, hd, test⟩ := exists_stage_test M s t A.x A.f A.point
  exact exists_next_stage_link A hq.point hr (test.mpr h) hd

end HigherToposTheory.WielandTower
