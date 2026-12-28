module

public import HigherToposTheory.Chapter7.WielandUniformPair
public import HigherToposTheory.Chapter7.WielandUniformCriterion

/-!
# Uniform pointed tests for the Wieland tower

Choose the two representatives together before specifying either pointed input.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UniformStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- One pair with unit descent detects compatibility on every pointed source
at both shifts, retaining the kernel presentations of both maps. -/
theorem exists_uniform_pair (M : UnstableModule) (s t : ℕ) :
    ∃ (q : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t)))
      (r : gem (generatorDegree M (s + 1) (s + t + 1)) ⟶ gem (generatorDegree M (s + 2) (s + t + 1))),
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
        (kernelVectors M (s + 1)) q ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t + 1)
        (kernelVectors M (s + 1)) r ∧
      UnitDescentPair (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t) q r ∧
      Presented M s t q ∧ Presented M s (t + 1) r ∧
      Tests M s t q ∧ Tests M s (t + 1) r := by
  obtain ⟨q, r, hq, hr, hd, pq, pr⟩ := exists_pair M s t
  exact ⟨q, r, hq, hr, hd, pq, pr, pq.tests M s t, pr.tests M s (t + 1)⟩

end HigherToposTheory.WielandTower.UniformStage
