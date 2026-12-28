module

import all Examples.WielandStageCoordinates
import HigherToposTheory.Chapter7.WielandUniformApplication

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UniformStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)
local notation "D" => generatorDegree M (s + 1) (s + t)
local notation "E" => generatorDegree M (s + 2) (s + t)

-- Fix the differential before choosing either input on the cyclic nerve.
example :
    ∃ q : gem D ⟶ gem E, Tests M s t q ∧
      StageCompatible M s t b2 (SSet.const (gemPoint D)) rfl ∧
      RelCylinder (.ofSimplex b2) (SSet.const (gemPoint D) ≫ q) (SSet.const (gemPoint E)) ∧
      ∃ (p : B2 ⟶ gem D) (hp : p.app _ b2 = gemPoint D),
        ¬ StageCompatible M s t b2 p hp ∧
        ¬ RelCylinder (.ofSimplex b2) (p ≫ q) (SSet.const (gemPoint E)) := by
  obtain ⟨q, _, hq, _, _, _, _, test, _⟩ := exists_uniform_pair M s t
  have hc : RelCylinder (.ofSimplex b2) (SSet.const (gemPoint D) ≫ q)
      (SSet.const (gemPoint E)) := by
    rw [const_comp, hq.point]
    exact RelCylinder.refl _ _
  obtain ⟨p, hp, h⟩ := cyclic_nonadditive M s t
  exact ⟨q, test, (test b2 (SSet.const (gemPoint D)) rfl).mp hc, hc,
    p, hp, h, mt (test b2 p hp).mp h⟩

end HigherToposTheory.WielandTower.UniformStage
