module

import HigherToposTheory.Chapter7.WielandCyclicLoops
import HigherToposTheory.Chapter7.WielandPolynomialTensor
import HigherToposTheory.Chapter7.WielandSingleDegree
import all HigherToposTheory.Chapter7.WielandResolutionTower

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod WielandUnstableSquares WielandUnstableSquares.TensorResolution

-- The loops and hsurj arguments of nullhomotopy_of_resolution_tower at B₂.
-- Only the graded Hom comparison is supplied. Looping lowers the degree
-- once more, including when the first subtraction already gave zero.
example (M : UnstableModule) (t : ℕ)
    (coeff : ∀ s r : ℕ, ((projectiveResolution M).P s).Hom
      (positivePolynomialTensor (single r)) ≃ PositiveTuple (generatorDegree M s r)) :
    ∃ loops : ∀ s, ((projectiveResolution M).P (s + 1)).Hom
      (positivePolynomialTensor (single (s + 1 + t))) →
        PClass b2 (loopPoint (gemPoint (generatorDegree M (s + 1) (s + t)))),
      ∀ s, Function.Surjective (loops s) := by
  have shift (s : ℕ) : generatorDegree M (s + 1) (s + 1 + t) =
      fun i => generatorDegree M (s + 1) (s + t) i - 1 := by
    funext i
    unfold generatorDegree
    omega
  have tuples (s : ℕ) : ((projectiveResolution M).P (s + 1)).Hom
      (positivePolynomialTensor (single (s + 1 + t))) ≃
        PositiveTuple (fun i => generatorDegree M (s + 1) (s + t) i - 1) := by
    rw [← shift s]
    exact coeff (s + 1) (s + 1 + t)
  refine ⟨fun s => cyclicLoopClass (generatorDegree M (s + 1) (s + t)) ∘ tuples s, ?_⟩
  intro s
  let d := generatorDegree M (s + 1) (s + t)
  exact (cyclicLoopClass_surjective d).comp (tuples s).surjective

end HigherToposTheory.WielandTower
