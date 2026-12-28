module

public import HigherToposTheory.Chapter7.WielandStageCoordinates
public import HigherToposTheory.Chapter7.WielandGeneratorDegree
import all HigherToposTheory.Chapter7.WielandStageCoordinates
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Reading the coordinates of a Wieland stage

The coordinates visible at the shift determine the entire graded map,
since every grade below the shift is a function space with empty domain.
-/

public section

open CategoryTheory SSet Simplicial
namespace HigherToposTheory.WielandTower
open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} (M : UnstableModule) (s t : ℕ) (x : X _⦋0⦌)
  (p : X ⟶ gem (generatorDegree M (s + 1) (s + t))) (hp : p.app _ x = gemPoint _)

local notation "U" => syzygy M (s + 1)
local notation "D" => generatorDegree M (s + 1) (s + t)

/-- A visible coordinate is the pointed class of the corresponding projection. -/
theorem stageCoord_apply (k : ℕ) (v : (U).grade k) (hk : s + t ≤ k) :
    stageCoord M s t x p hp k v hk =
      cast (congrArg (PointH x) (generatorDegree_apply M (s + 1) (s + t) ⟨k, v⟩))
        (pointRep x (p ≫ gemProjection D ⟨k, v⟩)
          (congrArg ((gemProjection D ⟨k, v⟩).app _) hp)) := by
  rfl

/-- Compatibility means that one unstable module map on the next syzygy
realizes every visible coordinate, including those exactly at the shift. -/
theorem stageCompatible_iff_lift :
    StageCompatible M s t x p hp ↔
      ∃ g : (U).Hom (shiftedModule (pointedSquares x) (s + t) (pointedSquares_adem x)),
        ∀ k (v : (U).grade k) (hk : s + t ≤ k),
          stageCoord M s t x p hp k v hk = g.map k v hk := by
  constructor
  · rintro ⟨ha, hs⟩
    exact ⟨⟨fun k => (AddMonoidHom.mk' (stageCoord M s t x p hp k) (ha k)).toZModLinearMap 2,
      hs⟩, fun _ _ _ => rfl⟩
  · rintro ⟨g, hg⟩
    have he (k) (v : (U).grade k) : stageCoord M s t x p hp k v = g.map k v :=
      funext (hg k v)
    exact ⟨fun k a b => by rw [he, he, he, map_add],
      fun i k a => by rw [he, he, g.comm_sq]⟩

end HigherToposTheory.WielandTower
