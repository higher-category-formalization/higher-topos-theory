module

import HigherToposTheory.Chapter7.WielandCompatibleInitial
import HigherToposTheory.Chapter7.WielandStagePull
import HigherToposTheory.Chapter7.WielandStageLink

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CompatibleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

-- The same first link works before any choice of pointed cyclic input.
example (M : UnstableModule) (t : ℕ) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (B : GeometricStage M t 1),
      Nonempty (StageLink (initialStage M t q hq) B) ∧
      ∀ f : PMap b2 (gemPoint (generatorDegree M 0 (0 + t))),
        StageCompatible M 0 t b2 (f.map ≫ q) (stagePull_point f hq.point) := by
  obtain ⟨q, hq, hc⟩ := exists_start M t
  obtain ⟨B, link⟩ := (initialStage M t q hq).exists_link_of_compatible hc
  exact ⟨q, hq, B, link, fun f => hc.pull f⟩

end HigherToposTheory.WielandTower.CompatibleTower
