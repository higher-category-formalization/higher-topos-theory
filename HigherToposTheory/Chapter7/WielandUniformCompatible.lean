module
public import HigherToposTheory.Chapter7.WielandUniformTest

/-!
# Compatibility of the universal differential

Restrict the evaluation at the identity to the kernel of the free cover.
This gives a single unstable module map for all the differential coordinates.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UniformStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable (M : UnstableModule) (s t : ℕ)
local notation "D" => (fun i => coverDegrees M (s + 1) i - (s + t))
local notation "E" => (fun i => coverDegrees M (s + 2) i - (s + t))
local notation "z" => gemPoint D

/-- The universal realization respects addition and shifted squares on the next syzygy. -/
theorem Represents.compatible {q : gem D ⟶ gem E} (a : Represents M s t q) :
    Compatible M s t q := by
  obtain ⟨A, _, realizes⟩ := a
  have hq : q.app _ z = gemPoint E := by
    funext j
    exact (realizes j).point
  refine ⟨hq, BrownGitler.precomp (kerIn (coverMap (syzygy M (s + 1)))) A, ?_⟩
  intro j h
  exact (realizes j).value h

end HigherToposTheory.WielandTower.UniformStage
