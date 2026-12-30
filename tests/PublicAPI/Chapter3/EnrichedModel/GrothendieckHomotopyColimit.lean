module

import HigherToposTheory

-- The localized Grothendieck construction as a homotopy colimit (HTT Lemma A.3.5.13)
example : List Lean.Name :=
  [``HigherToposTheory.ProjectiveCofibrantReplacement.postcomp,
    ``HigherToposTheory.ProjectiveCofibrantReplacement.postcomp_diagram,
    ``HigherToposTheory.ProjectiveCofibrantReplacement.postcomp_hom,
    ``HigherToposTheory.EnrichedModel.rank_grothW_source_le,
    ``HigherToposTheory.EnrichedModel.diagramWeakEquivalences_grothProjTrans,
    ``HigherToposTheory.EnrichedModel.grothLocalization_homotopyColimit,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.hasColimitsOfSize_enrichedCat,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.grothLocalization_homotopyColimit]
