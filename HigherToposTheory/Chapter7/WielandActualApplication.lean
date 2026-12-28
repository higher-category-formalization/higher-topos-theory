module

public import HigherToposTheory.Chapter7.WielandActualFamily
import all HigherToposTheory.Chapter7.WielandResolutionTower
import all HigherToposTheory.Chapter7.WielandStageCoordinates

/-!
# Corrected classes at a compatible geometric stage

For the tower in HTT Warning 7.2.2.31, apply the relation test to the
upper differential selected by the uniform pointed criterion.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ActualRange

open WielandUnstableSquares WielandUnstableSquares.TensorResolution UniformStage

/-- Choose both representatives together. The upper one admits a corrected
family with individual preimages and the simultaneous lifting criterion. -/
theorem exists_tested_stage {M : UnstableModule} {s t : ℕ}
    (A : GeometricStage M t s) (h : StageCompatible M s t A.x A.f A.point) :
    ∃ (q : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t)))
      (r : gem (generatorDegree M (s + 1) (s + t + 1)) ⟶ gem (generatorDegree M (s + 2) (s + t + 1))),
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
        (kernelVectors M (s + 1)) q ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t + 1)
        (kernelVectors M (s + 1)) r ∧
      UnitDescentPair (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t) q r ∧
      Presented M s t q ∧ Presented M s (t + 1) r ∧
      Tests M s t q ∧ Tests M s (t + 1) r ∧
      Tested A.f A.x (gemPoint _) A.point (s + t) (syzygy M (s + 2)) q := by
  obtain ⟨q, r, hq, hr, hd, pq, pr, tq, tr⟩ := exists_uniform_pair M s t
  refine ⟨q, r, hq, hr, hd, pq, pr, tq, tr, ?_⟩
  cases pq with
  | mk _ hc =>
    obtain ⟨hp, L, hl⟩ := hc
    exact tested_of_reads A.f A.x (gemPoint _) A.point (s + t) (syzygy M (s + 2)) q hp
      ((tq A.x A.f A.point).mpr h) L hl

end HigherToposTheory.WielandTower.ActualRange
