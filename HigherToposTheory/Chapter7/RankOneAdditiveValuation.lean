module

public import HigherToposTheory.Chapter7.RealValuationWeight
public import HigherToposTheory.Chapter7.RationalSpectrumComparison

/-!
# The actual additive valuation represented by a bounded real-valued point

The exponential weight at any negative rate is a bijection from the extended additive real
values to the nonnegative real values, reversing order. Invert it on the multiplicative map
underlying an actual bounded seminorm to obtain a bundled Mathlib additive valuation.
The inverse has the expected order comparisons and support, and recovers the normalized value
of a calibrated base scalar. The strict balls and the whole valuation are continuous for the
ring metric controlled by the original point's bound.

This supplies the literal rank-one valuation representative for the B2 comparison preceding
[HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802).
-/

public section

open Set Topology
open HigherToposTheory.RealValuationWeight

universe u v

namespace HigherToposTheory.BoundedSpectrum

variable {K : Type u} {A : Type v} [Ring K] [Ring A]
    {ι : K →+* A} {absK : K → ℝ} {N : Control A}
    (p : Points ι absK N) {k : ℝ} (hk : k < 0)

private noncomputable def pointAdditiveValue (a : A) : WithTop ℝ :=
  (weight_surj hk (nnHom p.property.1 a)).choose

private theorem weight_pointAdditiveValue (a : A) :
    weight k (pointAdditiveValue p hk a) = nnHom p.property.1 a :=
  (weight_surj hk (nnHom p.property.1 a)).choose_spec

/-- The actual Mathlib additive valuation of a point, obtained by inverting the normalized
exponential on its actual nonnegative real multiplicative values. -/
noncomputable def rankOneAdditiveValuation : AddValuation A (WithTop ℝ) :=
  AddValuation.of (pointAdditiveValue p hk) (by
    apply (weight_strictAnti hk).injective
    rw [weight_pointAdditiveValue, map_zero, weight_top]) (by
    apply (weight_strictAnti hk).injective
    rw [weight_pointAdditiveValue, map_one, weight_zero]) (by
    intro a b
    apply (weight_strictAnti hk).le_iff_ge.mp
    rw [(weight_strictAnti hk).antitone.map_min, weight_pointAdditiveValue,
      weight_pointAdditiveValue, weight_pointAdditiveValue]
    exact nn_ultra p.property.1 a b) (by
    intro a b
    apply (weight_strictAnti hk).injective
    rw [weight_pointAdditiveValue, weight_add, weight_pointAdditiveValue,
      weight_pointAdditiveValue, map_mul])

/-- Exponentiating the actual additive representative gives exactly the original point. -/
@[simp] theorem weight_rankOneAdditiveValuation (a : A) :
    weight k (rankOneAdditiveValuation p hk a) = nnHom p.property.1 a :=
  weight_pointAdditiveValue p hk a

/-- Comparisons in the rank-one additive representative are exactly reversed real comparisons. -/
theorem rankOneAdditiveValuation_le_iff (a b : A) :
    rankOneAdditiveValuation p hk a ≤ rankOneAdditiveValuation p hk b ↔ p.val b ≤ p.val a := by
  rw [← (weight_strictAnti hk).le_iff_ge, weight_rankOneAdditiveValuation,
    weight_rankOneAdditiveValuation, nn_comparisons]

/-- The support of the additive representative is exactly the original vanishing locus. -/
theorem rankOneAdditiveValuation_top_iff (a : A) :
    rankOneAdditiveValuation p hk a = ⊤ ↔ p.val a = 0 := by
  rw [← (weight_strictAnti hk).injective.eq_iff, weight_rankOneAdditiveValuation, weight_top]
  exact NNReal.coe_eq_zero.symm

/-- At the rate selected by a scalar of nonzero absolute value less than one, its image in the
rank-one additive representative has value one. -/
theorem rankOneAdditiveValuation_parameter (c : K) (hc : 0 < absK c) (hsmall : absK c < 1) :
    rankOneAdditiveValuation p (rate_neg hc hsmall) (ι c) = 1 := by
  apply (weight_strictAnti (rate_neg hc hsmall)).injective
  rw [weight_rankOneAdditiveValuation]
  apply NNReal.coe_injective
  change p.val (ι c) = (weight (rate (absK c)) (1 : WithTop ℝ) : ℝ)
  rw [p.property.1.extBase, weight_one_rate hc]

variable [PseudoMetricSpace A]

/-- The actual additive representative is continuous into the order topology on extended reals
when control differences are bounded by the ring metric. -/
theorem continuous_rankOneAdditiveValuation (hcontrol : ∀ x y : A, N.value (x-y) ≤ dist x y) :
    Continuous (rankOneAdditiveValuation p hk) := by
  have hp := continuous_point p hcontrol
  apply OrderTopology.continuous_iff.mpr
  intro a
  constructor
  · have he : {x : A | a < rankOneAdditiveValuation p hk x} =
        {x : A | p.val x < (weight k a : ℝ)} := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← (weight_strictAnti hk).lt_iff_gt]
      rw [weight_rankOneAdditiveValuation]
      rfl
    change IsOpen {x : A | a < rankOneAdditiveValuation p hk x}
    rw [he]
    exact isOpen_lt hp continuous_const
  · have he : {x : A | rankOneAdditiveValuation p hk x < a} =
        {x : A | (weight k a : ℝ) < p.val x} := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← (weight_strictAnti hk).lt_iff_gt]
      rw [weight_rankOneAdditiveValuation]
      rfl
    change IsOpen {x : A | rankOneAdditiveValuation p hk x < a}
    rw [he]
    exact isOpen_lt continuous_const hp

end HigherToposTheory.BoundedSpectrum
