module

import HigherToposTheory

-- ToposCotensors / PresheafToposCotensorExistence / ToposCotensorExistence (HTT Proposition 6.3.4.9)
example : List Lean.Name :=
  [``HigherToposTheory.IsToposCotensor,
    ``HigherToposTheory.ambientSmall,
    ``HigherToposTheory.ToposCotensorStatement,
    ``HigherToposTheory.isToposCotensor_iff_algebraicPrecomposition,
    ``HigherToposTheory.PresheafToposCotensors.exists_ambientLevelwiseLexCompletion,
    ``HigherToposTheory.PresheafToposCotensors.curryFullIso,
    ``HigherToposTheory.PresheafToposCotensors.areHomotopic_pre_app,
    ``HigherToposTheory.PresheafToposCotensors.algebraicPrecomposition_restrict,
    ``HigherToposTheory.PresheafToposCotensors.exists_presheafToposCotensor,
    ``HigherToposTheory.ToposCotensorExistence.exists_finiteLimitPresheafLocalization_of_isInfinityTopos,
    ``HigherToposTheory.ToposCotensorExistence.hasPullbacksCommutingWithFilteredColimits_presheaves,
    ``HigherToposTheory.ToposCotensorExistence.exists_smallGeneratingSet_invertedArrows_of_presheafLocalization,
    ``HigherToposTheory.ToposCotensorExistence.algebraicInverting,
    ``HigherToposTheory.ToposCotensorExistence.algebraicLocalizationPrecomposition,
    ``HigherToposTheory.ToposCotensorExistence.categoricalEquivalences_algebraicLocalizationPrecomposition,
    ``HigherToposTheory.ToposCotensorExistence.exists_toposCotensor,
    ``HigherToposTheory.ToposCotensorExistence.toposCotensorStatement]
