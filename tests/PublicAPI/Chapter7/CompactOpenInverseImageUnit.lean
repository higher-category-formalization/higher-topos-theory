module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``preimageCollageExtension,
  ``presheafInverseImage,
  ``preimageCollageExtension_isLeftAdjoint,
  ``preimageCollageExtension_comp_source,
  ``isColimitDiagram_preimageCollageExtension,
  ``compactOpenSourceSheafification,
  ``presheafInverseImage_sheafification_isLeftAdjoint,
  ``preimagePresheaf,
  ``areHomotopic_compactOpen_preimagePresheaf,
  ``isCompactOpenSheaf_presheafImage,
  ``preimageSheafificationAdjunction,
  ``isIso_preimageSheafification_unit,
  ``areHomotopic_compactOpen_sheafPullback_image]
