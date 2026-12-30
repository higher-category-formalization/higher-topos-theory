module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Rank-one rational topology, specialization and separated quotient
example : List Lean.Name :=
  [``HigherToposTheory.BoundedSpectrum.asValuation,
    ``HigherToposTheory.BoundedSpectrum.eq_of_weakOrder,
    ``HigherToposTheory.BoundedSpectrum.valuation_isEquiv_iff,
    ``HigherToposTheory.BoundedSpectrum.RationalSandwich,
    ``HigherToposTheory.BoundedSpectrum.continuous_to_points_of_sandwich,
    ``HigherToposTheory.BoundedSpectrum.rationalTopology,
    ``HigherToposTheory.BoundedSpectrum.isOpen_rationalLocus,
    ``HigherToposTheory.BoundedSpectrum.continuous_id_rationalTopology,
    ``HigherToposTheory.BoundedSpectrum.rankOneAdditiveValuation,
    ``HigherToposTheory.BoundedSpectrum.weight_rankOneAdditiveValuation,
    ``HigherToposTheory.BoundedSpectrum.rankOneAdditiveValuation_le_iff,
    ``HigherToposTheory.BoundedSpectrum.rankOneAdditiveValuation_top_iff,
    ``HigherToposTheory.BoundedSpectrum.rankOneAdditiveValuation_parameter,
    ``HigherToposTheory.BoundedSpectrum.continuous_rankOneAdditiveValuation,
    ``HigherToposTheory.RationalValuationTopology.Admits,
    ``HigherToposTheory.RationalValuationTopology.domain,
    ``HigherToposTheory.RationalValuationTopology.rationalTopology,
    ``HigherToposTheory.RationalValuationTopology.gens_eq_numerator_unit_ideal,
    ``HigherToposTheory.RationalValuationTopology.isOpen_ideal_iff_eq_top,
    ``HigherToposTheory.RationalValuationTopology.gens_eq_open_numerator_ideal,
    ``HigherToposTheory.RationalValuationTopology.specialize_iff_vertical,
    ``HigherToposTheory.RationalValuationTopology.norm_eq_of_vertical,
    ``HigherToposTheory.RationalValuationTopology.rankOne_greatest,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData.point,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData.continuous_point,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData.inseparable_iff_raw_equiv,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData.greatest_of_equivalent,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData.rankOneRepresentative_point,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData.point_surjective_of_realization,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData.comparison,
    ``HigherToposTheory.CalibratedValuativeQuotient.CalibrationData.comparison_proj]
