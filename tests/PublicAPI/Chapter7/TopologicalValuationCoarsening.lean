module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- TopologicalValuationCoarsening, RealValuationWeight, CalibratedValuationSpectrum
example : List Lean.Name :=
  [``HigherToposTheory.NormalizedRealCoarsening.calibrate_addValuation,
    ``HigherToposTheory.NormalizedRealCoarsening.liftTop,
    ``HigherToposTheory.NormalizedRealCoarsening.power_cut,
    ``HigherToposTheory.NormalizedRealCoarsening.normalizedAddValuation,
    ``HigherToposTheory.NormalizedRealCoarsening.normalizedAddValuation_apply,
    ``HigherToposTheory.NormalizedRealCoarsening.normalizedAddValuation_top_iff,
    ``HigherToposTheory.NormalizedRealCoarsening.normalizedAddValuation_supp,
    ``HigherToposTheory.NormalizedRealCoarsening.normalizedAddValuation_parameter,
    ``HigherToposTheory.NormalizedRealCoarsening.normalizedAddValuation_balls_open,
    ``HigherToposTheory.NormalizedRealCoarsening.continuous_normalizedAddValuation,
    ``HigherToposTheory.RealValuationWeight.weight,
    ``HigherToposTheory.RealValuationWeight.weightOrderIso,
    ``HigherToposTheory.RealValuationWeight.weight_continuous,
    ``HigherToposTheory.RealValuationWeight.normalized,
    ``HigherToposTheory.RealValuationWeight.normalized_ultra,
    ``HigherToposTheory.RealValuationWeight.normalized_comparison,
    ``HigherToposTheory.RealValuationWeight.normalized_zero_iff,
    ``HigherToposTheory.RealValuationWeight.normalized_continuous,
    ``HigherToposTheory.RealValuationWeight.calibrated_ext,
    ``HigherToposTheory.RealValuationWeight.base_agreement,
    ``HigherToposTheory.RealValuationWeight.base_order_of_integral,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedAddValuation,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_parameter,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_comparison,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_zero_iff,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_continuous,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_base_agreement,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_base_agreement_of_integral,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_laws,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_mem_locus,
    ``HigherToposTheory.CalibratedValuationSpectrum.calibratedSeminorm_mem_locus_of_integral]
