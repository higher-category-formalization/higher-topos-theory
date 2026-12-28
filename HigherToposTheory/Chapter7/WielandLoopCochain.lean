module

public import HigherToposTheory.Chapter7.WielandCyclicLoops
public import HigherToposTheory.Chapter7.WielandResolutionTuple

/-!
# Representing the loops in the cyclic nerve obstruction diagram

Looping lowers the generator degree by one more than the shift of the
attaching map. Truncated subtraction enforces pointedness in degree zero.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)

/-- The coefficient tuple for a loop uses the next shift, with the same generators. -/
noncomputable def loopCoefficientEquiv :
    ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t))) ≃
      PositiveTuple (fun i => generatorDegree M (s + 1) (s + t) i - 1) := by
  refine (resolutionTupleEquiv M (s + 1) (s + 1 + t)).symm.trans ?_
  refine Equiv.piCongrRight fun i => Equiv.subtypeEquivRight fun a => ?_
  rw [show s + 1 + t = s + t + 1 by omega, generatorDegree_succ_shift]

/-- Realize the cochain by the loop cylinder for its tuple of coefficients. -/
noncomputable def loopCochain
    (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    PClass b2 (loopPoint (gemPoint (generatorDegree M (s + 1) (s + t)))) :=
  cyclicLoopClass _ (loopCoefficientEquiv M s t a)

/-- All pointed loop classes occur, including for an infinite family of generators. -/
theorem loopCochain_surjective : Function.Surjective (loopCochain M s t) :=
  (cyclicLoopClass_surjective _).comp (loopCoefficientEquiv M s t).surjective

end HigherToposTheory.WielandTower
