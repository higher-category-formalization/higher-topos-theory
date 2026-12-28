module

public import HigherToposTheory.Chapter7.WielandStageRead
import HigherToposTheory.Chapter7.WielandEvaluatedFree
import HigherToposTheory.Chapter7.BrownGitlerDetection
import all HigherToposTheory.Chapter7.WielandResolutionTower
import all HigherToposTheory.Chapter7.WielandStageCoordinates

/-!
# The initial compatible Wieland stage

For HTT Warning 7.2.2.31, evaluate the free cover on the identity of the
whole source product. Restricting this evaluation to the first syzygy
gives a single map reading every visible coordinate of the matrix.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CompatibleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Choose a first differential compatible on its entire source at any shift. -/
theorem exists_start (M : UnstableModule) (t : ℕ) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q),
      StageCompatible M 0 t (gemPoint _) q hq.point := by
  obtain ⟨A, hA⟩ := exists_identity_evaluation (coverDegrees M 0) (0 + t) (pointedSquares_adem _)
  obtain ⟨q, hq, action⟩ := hA.coordinates (coverDegrees M 1) (kernelVectors M 0)
  refine ⟨_, action, (stageCompatible_iff_lift M 0 t _ _ action.point).2 ?_⟩
  refine ⟨BrownGitler.precomp (kerIn (coverMap (syzygy M 0))) A, ?_⟩
  intro k v hk
  exact (hq ⟨k, v⟩).value hk

end HigherToposTheory.WielandTower.CompatibleTower
