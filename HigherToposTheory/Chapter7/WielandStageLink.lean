module

public import HigherToposTheory.Chapter7.WielandStageCoordinates
public import HigherToposTheory.Chapter7.WielandNextStageLink
import all HigherToposTheory.Chapter7.WielandStageCoordinates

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
theorem GeometricStage.exists_link_of_compatible {M : UnstableModule} {t s : ℕ}
    (A : GeometricStage M t s)
    (h : StageCompatible M s t A.x A.f A.point) :
    ∃ B : GeometricStage M t (s + 1), Nonempty (StageLink A B) := by
  obtain ⟨q, r, hq, hr, hd, test⟩ := exists_stage_test M s t A.x A.f A.point
  exact exists_next_stage_link A hq.point hr (test.mpr h) hd

variable {X : SSet.{0}} (M : UnstableModule) (s t : ℕ) (x : X _⦋0⦌)

/-- A constant attachment has zero coordinates in every shifted degree. -/
theorem stageCompatible_const :
    StageCompatible M s t x (SSet.const (gemPoint _)) rfl := by
  have hz (k : ℕ) (v : (syzygy M (s + 1)).grade k) :
      stageCoord M s t x (SSet.const (gemPoint _)) rfl k v = 0 := by
    funext _
    exact pointRep_zero x (k - (s + t))
  constructor
  · intro k a b
    rw [hz, hz, hz, add_zero]
  · intro i k a
    rw [hz, hz, map_zero]

/-- The constant attachment on any pointed simplicial set admits a successor. -/
theorem exists_link_of_const :
    ∃ B : GeometricStage M t (s + 1),
      Nonempty (StageLink (⟨X, x, SSet.const (gemPoint _), rfl⟩ : GeometricStage M t s) B) :=
  GeometricStage.exists_link_of_compatible _ (stageCompatible_const M s t x)

end HigherToposTheory.WielandTower
