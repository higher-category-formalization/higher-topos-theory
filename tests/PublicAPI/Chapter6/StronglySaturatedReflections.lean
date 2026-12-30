module

import HigherToposTheory

-- StronglySaturatedReflections
example : List Lean.Name :=
  [``HigherToposTheory.LocalEquivalences.IsStronglySaturated.mem_iff_of_nonempty_iso,
    ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.mem_iff_of_square,
    ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.mem_iff_comp_of_unit,
    ``HigherToposTheory.LocalEquivalences.IsStronglySaturated.preimage_of_reflection,
    ``HigherToposTheory.AdjunctionUnitTransformation.component_mem_invertedArrows,
    ``HigherToposTheory.areHomotopic_curry_iff,
    ``HigherToposTheory.areHomotopic_comp_ihom_map_of_areHomotopic_id,
    ``HigherToposTheory.areHomotopic_of_isColimitDiagram_of_areHomotopic_base,
    ``HigherToposTheory.edgeOfArrowVertex_ihom_map_app,
    ``HigherToposTheory.arrowVertex_ihom_map_app,
    ``HigherToposTheory.invertedArrows_subset_invertedArrows_comp,
    ``HigherToposTheory.IsQuasicategoryLeftAdjoint.exists_isInfinityLimit_target
]
