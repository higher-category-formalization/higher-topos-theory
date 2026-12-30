module

import HigherToposTheory

-- PresheafDiagramComparison (HTT Proposition 5.1.1.1)
example : List Lean.Name :=
  [``HigherToposTheory.PresheafModels.strictDiagram,
    ``HigherToposTheory.PresheafModels.gradedOfParam,
    ``HigherToposTheory.PresheafModels.paramOfGraded,
    ``HigherToposTheory.PresheafModels.homToDiagram,
    ``HigherToposTheory.PresheafModels.diagramToHom,
    ``HigherToposTheory.PresheafModels.homDiagramIso,
    ``HigherToposTheory.PresheafModels.homToDiagram_id,
    ``HigherToposTheory.PresheafModels.homToDiagram_comp,
    ``HigherToposTheory.PresheafModels.isCofibrant_iff_of_equivalence,
    ``HigherToposTheory.PresheafModels.isFibrant_iff_of_equivalence,
    ``HigherToposTheory.PresheafModels.isCofibrant_strictDiagram_iff,
    ``HigherToposTheory.PresheafModels.isFibrant_strictDiagram_iff,
    ``HigherToposTheory.PresheafModels.presheafToStrictBifibrant,
    ``HigherToposTheory.PresheafModels.strictToPresheafBifibrant,
    ``HigherToposTheory.PresheafModels.presheafBifibrantNerveIso,
    ``HigherToposTheory.PresheafModels.presheafModelNerveIso,
    ``HigherToposTheory.PresheafModels.presheafModelRestrictionMap,
    ``HigherToposTheory.PresheafModels.presheafModelRestrictionMap_isCategoricalEquivalence,
    ``HigherToposTheory.PresheafModels.presheafModels_isCategoricalEquivalence]
