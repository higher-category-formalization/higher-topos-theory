module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``prescribedPresheafInverseImageAdjunction,
  ``prescribedPresheafInverseImageAdjunction_unit,
  ``compositeSheafInverseImageAdjunction,
  ``map_compositeSheafInverseImageAdjunction_unit,
  ``compositeSheafInverseImage_unit_transport,
  ``isIso_compositeSheafInverseImageAdjunction_unit]
