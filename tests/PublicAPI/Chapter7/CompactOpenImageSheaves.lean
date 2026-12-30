module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``imageCompactOpens,
  ``imageCompactOpens_inf,
  ``compactOpenImagePresheaf,
  ``isCompactOpenSheaf_comp_imageCompactOpens,
  ``isCompactOpenSheaf_comp_openChartMap]
