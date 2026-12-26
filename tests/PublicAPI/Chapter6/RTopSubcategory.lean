module

import HigherToposTheory

open HigherToposTheory

-- RTopSubcategory (HTT Definition 6.3.1.5)
example : List Lean.Name :=
  [``RTop,
    ``IsRTopMorphism,
    ``isRTopMorphism_id,
    ``IsRTopMorphism.comp,
    ``isRTopMorphism_iff_of_areHomotopic,
    ``isRTopMorphism_of_categoricalEquivalence,
    ``isRTopMorphism_iff_exists_geometricMorphism,
    ``RTopHObj,
    ``IsRTopHomotopyHom,
    ``isRTopHomotopyHom_iff_exists,
    ``isRTopHomotopyHom_id,
    ``IsRTopHomotopyHom.comp,
    ``RTopHInclusion,
    ``RTopHInclusion_obj_injective,
    ``RTop_eq_homotopySubcategory,
    ``RTopPullbackIso,
    ``RTopPullbackIso_hom_fst,
    ``LTopPullbackIso,
    ``LTopPullbackIso_hom_fst,
    ``innerFibration_RTop_ι,
    ``quasicategory_RTop,
    ``isVertexEdgeDetermined_RTop,
    ``mem_RTop_vertex_iff,
    ``mem_RTop_edge_iff,
    ``mem_RTop_edgeEquiv_symm_iff,
    ``mem_LTop_edgeEquiv_symm_iff,
    ``mem_RTop_of_isIso_source,
    ``mem_RTop_of_isIso_target,
    ``mem_LTop_of_isIso_source,
    ``mem_LTop_of_isIso_target,
    ``LTop_le_prL,
    ``RTop_le_prR,
    ``isLimitDiagram_RTop_of_detection,
    ``canonicalAntiequivalence_LTop_RTop]
