module

public import HigherToposTheory.Chapter7.WielandStageRead
public import HigherToposTheory.Chapter7.WielandMatrixDifferential

/-!
# Compatibility of the initial comparison

For HTT Warning 7.2.2.31, the map on the first syzygy supplied by the initial
comparison witnesses compatibility of the very same matrix at stage zero.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.StartTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable (M : UnstableModule) (t : ℕ)

local notation "y" => gemPoint (generatorDegree M 0 (0 + t))
local notation "F" => generatorDegree M 1 (0 + t)

/-- The visible coordinates of the initial comparison give the required stage lift. -/
theorem compatible
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem F)
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (h : ∃ G : (syzygy M 1).Hom
        (shiftedModule (pointedSquares y) (0 + t) (pointedSquares_adem y)),
      ∀ i : Σ k, (syzygy M 1).grade k, ∀ hi : 0 + t ≤ i.1,
        cast (congrArg (PointH y) (generatorDegree_apply M 1 (0 + t) i))
          (pointRep y (q ≫ gemProjection F i) (congrArg ((gemProjection F i).app _) hq.point)) =
          G.map i.1 i.2 hi) :
    StageCompatible M 0 t y q hq.point := by
  obtain ⟨G, hG⟩ := h
  refine (stageCompatible_iff_lift M 0 t y q hq.point).2 ⟨G, ?_⟩
  intro k v hk
  rw [stageCoord_apply]
  exact hG ⟨k, v⟩ hk

end HigherToposTheory.WielandTower.StartTower
