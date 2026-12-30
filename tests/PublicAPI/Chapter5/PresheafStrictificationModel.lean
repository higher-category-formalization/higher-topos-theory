module

import HigherToposTheory

-- PresheafStrictificationModel (HTT Proposition 5.1.1.1, the map f)
example : List Lean.Name :=
  [``HigherToposTheory.PresheafModels.componentOpIso,
    ``HigherToposTheory.PresheafModels.bergnerWeakEquivalences_opHom,
    ``HigherToposTheory.PresheafModels.sSetEnrichment_comp,
    ``HigherToposTheory.PresheafModels.KanQuillenBifibrant,
    ``HigherToposTheory.PresheafModels.bifibrantNerveSpacesIso,
    ``HigherToposTheory.PresheafModels.strictPresheafModel,
    ``HigherToposTheory.PresheafModels.opRealizationMap,
    ``HigherToposTheory.PresheafModels.opRealizationMap_bergner,
    ``HigherToposTheory.PresheafModels.presheafRestrictionNerveMap,
    ``HigherToposTheory.PresheafModels.presheafRestrictionNerveMap_isCategoricalEquivalence,
    ``HigherToposTheory.PresheafModels.presheafStrictificationMap,
    ``HigherToposTheory.PresheafModels.presheafStrictificationMap_isCategoricalEquivalence,
    ``HigherToposTheory.PresheafModels.presheafModels_equivalences]
