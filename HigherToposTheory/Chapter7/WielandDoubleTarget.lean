module

public import HigherToposTheory.Chapter7.WielandDoubleValue
public import HigherToposTheory.Chapter7.WielandMatrixDifferential

/-!
# Double-loop targets for the outgoing resolution differential

In the tower for HTT Warning 7.2.2.31, a loop at stage `s + 1` gives the
target of the double-loop test at stage `s`. The two presentations impose
the same vanishing condition even when the shifted degree is zero.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable (M : UnstableModule) (s t : ℕ)
    (a : ((projectiveResolution M).P (s + 2)).Hom (positivePolynomialTensor (single (s + 2 + t))))

/-- View the successor loop coefficients as the double-loop target at the current shift. -/
def doubleTarget : DoubleTuple (coverDegrees M (s + 2)) (s + t) :=
  fun i =>
    let x := loopCoefficientEquiv M (s + 1) t a i
    ⟨x.val, fun h => x.property (by
      change generatorDegree M (s + 2) (s + 1 + t) i - 1 = 0
      rw [show s + 1 + t = s + t + 1 from Nat.succ_add s t,
        generatorDegree_succ_shift, generatorDegree_apply]
      exact h)⟩

/-- Reindexing the target leaves every coefficient unchanged. -/
theorem doubleTarget_val (i : Σ k, (syzygy M (s + 2)).grade k) :
    (doubleTarget M s t a i).val = (loopCoefficientEquiv M (s + 1) t a i).val := rfl

/-- The double-loop target reads the cochain on generators above the second shift. -/
theorem reads_doubleTarget :
    Reads (coverDegrees M (s + 2)) (s + 2 + t) (doubleTarget M s t a) a :=
  fun i hi => reads_loopCoefficientEquiv M (s + 1) t a i hi

end HigherToposTheory.WielandTower
