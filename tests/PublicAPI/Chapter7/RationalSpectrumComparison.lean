module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Rational fraction spectra and actual completed residue fields
example : List Lean.Name :=
  [``HigherToposTheory.BoundedSpectrum.clearedSubring,
    ``HigherToposTheory.BoundedSpectrum.rationalPull_injective,
    ``HigherToposTheory.BoundedSpectrum.rationalPull_closedEmbedding,
    ``HigherToposTheory.BoundedSpectrum.rationalLocus,
    ``HigherToposTheory.BoundedSpectrum.pull_mem_rational,
    ``HigherToposTheory.BoundedSpectrum.extends_via_evaluation,
    ``HigherToposTheory.BoundedSpectrum.rationalPullHomeo,
    ``HigherToposTheory.BoundedSpectrum.ResidueRing,
    ``HigherToposTheory.BoundedSpectrum.ResidueFractionField,
    ``HigherToposTheory.BoundedSpectrum.CompletedResidueField,
    ``HigherToposTheory.BoundedSpectrum.residueEvaluation,
    ``HigherToposTheory.BoundedSpectrum.norm_residueEvaluation,
    ``HigherToposTheory.BoundedSpectrum.residueEvaluation_eq_zero_iff,
    ``HigherToposTheory.BoundedSpectrum.completedResidueField_ultra,
    ``HigherToposTheory.GaussPolynomialCompletion.GaussCompletion,
    ``HigherToposTheory.GaussPolynomialCompletion.polynomialMap,
    ``HigherToposTheory.GaussPolynomialCompletion.denseRange_polynomialMap,
    ``HigherToposTheory.GaussPolynomialCompletion.C,
    ``HigherToposTheory.GaussPolynomialCompletion.X,
    ``HigherToposTheory.GaussPolynomialCompletion.norm_C,
    ``HigherToposTheory.GaussPolynomialCompletion.norm_X_pow,
    ``HigherToposTheory.GaussPolynomialCompletion.eval,
    ``HigherToposTheory.GaussPolynomialCompletion.eval_C,
    ``HigherToposTheory.GaussPolynomialCompletion.eval_X,
    ``HigherToposTheory.GaussPolynomialCompletion.norm_eval_le,
    ``HigherToposTheory.RationalFractionRelations.relationIdeal,
    ``HigherToposTheory.RationalFractionRelations.denominator_isUnit,
    ``HigherToposTheory.RationalFractionSpectrum.ChartRing,
    ``HigherToposTheory.RationalFractionSpectrum.ρ,
    ``HigherToposTheory.RationalFractionSpectrum.ratio,
    ``HigherToposTheory.RationalFractionSpectrum.dense_cleared,
    ``HigherToposTheory.RationalFractionSpectrum.range_awayLift_eq_cleared,
    ``HigherToposTheory.RationalFractionSpectrum.denseRange_awayLift,
    ``HigherToposTheory.RationalFractionSpectrum.isClosedEmbedding_pull,
    ``HigherToposTheory.RationalFractionSpectrum.extends_rational_point,
    ``HigherToposTheory.RationalFractionSpectrum.range_pull_eq_rationalLocus,
    ``HigherToposTheory.RationalFractionSpectrum.isClosed_rationalLocus,
    ``HigherToposTheory.RationalFractionSpectrum.rationalSpectrumHomeo,
    ``HigherToposTheory.RationalFractionSpectrum.rationalSpectrumHomeo_eval]
