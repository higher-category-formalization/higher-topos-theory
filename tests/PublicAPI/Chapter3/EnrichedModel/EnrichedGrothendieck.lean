module

import HigherToposTheory

-- The Grothendieck construction of a poset-indexed diagram (HTT A.3.5.11 and A.3.5.12)
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.groth,
    ``HigherToposTheory.EnrichedModel.grothHom_of_le,
    ``HigherToposTheory.EnrichedModel.grothHomIsInitial,
    ``HigherToposTheory.EnrichedModel.grothFiltration,
    ``HigherToposTheory.EnrichedModel.grothW,
    ``HigherToposTheory.EnrichedModel.grothProj,
    ``HigherToposTheory.EnrichedModel.grothW_proj,
    ``HigherToposTheory.EnrichedModel.stageInclusion_grothProj,
    ``HigherToposTheory.EnrichedModel.grothProjLocalized,
    ``HigherToposTheory.EnrichedModel.grothProjTrans,
    ``HigherToposTheory.EnrichedModel.grothSection,
    ``HigherToposTheory.EnrichedModel.grothSection_grothProj,
    ``HigherToposTheory.EnrichedModel.weakEquivalence_grothProjLocalized_iff]
