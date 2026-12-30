module

import HigherToposTheory

open HigherToposTheory

-- Normalized abelian Čech nerve and its augmentation
example : List Lean.Name := [
  ``AbelianCechMooreComplex.isZero_X,
  ``AbelianCechMooreComplex.degreeZeroIso,
  ``AbelianCechMooreComplex.degreeOneIso,
  ``AbelianCechMooreComplex.d_one_zero,
  ``AbelianCechMooreComplex.normalizedIso,
  ``AbelianCechMooreComplex.normalizedIso_hom_naturality,
  ``AbelianCechMooreComplex.normalizedNatIso,
  ``AbelianCechMooreComplex.doldKanNIso,
  ``AbelianCechMooreComplex.normalizedAugmentation,
  ``AbelianCechMooreComplex.normalizedAugmentation_naturality,
  ``AbelianCechMooreComplex.cechAugmentation_eq,
  ``AbelianCechMooreComplex.quasiIso_cechAugmentation_iff,
  ``AbelianCechMooreComplex.mappedAugmentedCechIso,
  ``AbelianCechMooreComplex.quasiIso_mappedAugmentation_iff,
  ``AbelianCechMooreComplex.projective_iff_quasiIso_homCechAugmentation]
