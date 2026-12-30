module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- QuotientSeminormSpectrum and NormedQuotientSpectrum (HTT 7.3.6.10 analytic prerequisite)
example : List Lean.Name :=
  [``HigherToposTheory.BoundedSpectrum.QuotientControl,
    ``HigherToposTheory.BoundedSpectrum.kernelLocus,
    ``HigherToposTheory.BoundedSpectrum.kernelLocus_closed,
    ``HigherToposTheory.BoundedSpectrum.descend_apply,
    ``HigherToposTheory.BoundedSpectrum.quotientHomeo,
    ``HigherToposTheory.BoundedSpectrum.quotientHomeo_val,
    ``HigherToposTheory.BoundedSpectrum.range_pull_of_quotient,
    ``HigherToposTheory.BoundedSpectrum.isClosedEmbedding_pull_of_quotient,
    ``HigherToposTheory.BoundedSpectrum.quotientHomeo_symm_apply,
    ``HigherToposTheory.BoundedSpectrum.kernelLocus_eq_univ_of_nil,
    ``HigherToposTheory.BoundedSpectrum.infControl,
    ``HigherToposTheory.BoundedSpectrum.infQuotient,
    ``HigherToposTheory.BoundedSpectrum.infQuotientHomeo,
    ``HigherToposTheory.BoundedSpectrum.infControl_unique,
    ``HigherToposTheory.BoundedSpectrum.normControl,
    ``HigherToposTheory.BoundedSpectrum.idealQuotientControl,
    ``HigherToposTheory.BoundedSpectrum.infControl_value_eq_idealQuotient_norm,
    ``HigherToposTheory.BoundedSpectrum.mem_kernelLocus_ideal_iff,
    ``HigherToposTheory.BoundedSpectrum.idealQuotientHomeo,
    ``HigherToposTheory.BoundedSpectrum.idealQuotientHomeo_apply,
    ``HigherToposTheory.BoundedSpectrum.nilpotentIdealQuotientHomeo,
    ``HigherToposTheory.BoundedSpectrum.nilpotentIdealQuotientHomeo_apply]
