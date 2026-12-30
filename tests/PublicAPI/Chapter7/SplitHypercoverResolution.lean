module

import HigherToposTheory

open CategoryTheory HigherToposTheory

-- Split resolutions and the unconditional hypercover refinement
example : List Lean.Name := [
  ``SplitHypercoverResolution.attach,
  ``SplitHypercoverResolution.resolution,
  ``SplitHypercoverResolution.toBase,
  ``SplitHypercoverResolution.exists_toBase_lift,
  ``SplitHypercoverResolution.strictLocalAcyclic_toBase,
  ``SplitHypercoverResolution.cellDecomp_bijective,
  ``SplitHypercoverResolution.levels_isCoproduct,
  ``SplitHypercoverResolution.splitting,
  ``SplitHypercoverResolution.nondegenerate_isCoproduct,
  ``SplitHypercoverResolution.isSplitHypercover_toBase_comp,
  ``SplitHypercoverResolution.hasSplitResolutions,
  ``SplitHypercoverResolution.exists_split_refinement_unconditional,
  ``SplitHypercoverResolution.exists_common_split_refinement]
