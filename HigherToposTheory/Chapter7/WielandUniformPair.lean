module

public import HigherToposTheory.Chapter7.WielandUniformCompatible
import all HigherToposTheory.Chapter7.WielandResolutionTower

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UniformStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Choose both differential representatives before specifying any pointed input.
Evaluating at the two identities gives presentations on the entire source products
while preserving unit descent between their coordinates. -/
theorem exists_pair (M : UnstableModule) (s t : ℕ) :
    ∃ (q : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t)))
      (r : gem (generatorDegree M (s + 1) (s + t + 1)) ⟶ gem (generatorDegree M (s + 2) (s + t + 1))),
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
        (kernelVectors M (s + 1)) q ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t + 1)
        (kernelVectors M (s + 1)) r ∧
      UnitDescentPair (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t) q r ∧
      Presented M s t q ∧ Presented M s (t + 1) r := by
  obtain ⟨A, hA⟩ := exists_identity_evaluation (coverDegrees M (s + 1)) (s + t)
    (pointedSquares_adem _)
  obtain ⟨B, hB⟩ := exists_identity_evaluation (coverDegrees M (s + 1)) (s + t + 1)
    (pointedSquares_adem _)
  obtain ⟨q, r, hq, hr, mq, mr, hd⟩ :=
    hA.pairedCoordinates hB (coverDegrees M (s + 2)) (kernelVectors M (s + 1))
  refine ⟨_, _, mq, mr, .mk ?_, ?_, ?_⟩
  · intro j
    rw [gemLift_projection, gemLift_projection]
    exact hd j
  · have rep : Represents M s t (gemLift _ q) := by
      refine ⟨A, hA, fun j => ?_⟩
      rw [gemLift_projection]
      exact hq j
    exact .mk rep (rep.compatible M s t)
  · have rep : Represents M s (t + 1) (gemLift _ r) := by
      refine ⟨B, hB, fun j => ?_⟩
      rw [gemLift_projection]
      exact hr j
    exact .mk rep (rep.compatible M s (t + 1))

end HigherToposTheory.WielandTower.UniformStage
