module

import HigherToposTheory

open HigherToposTheory.DoldKanMappingFibers

-- Dold–Kan path objects and mapping fibers (HTT 4.4.5.1 input, Hub #4097)
example : List Lean.Name := [
  ``fibration_of_surjOn_hornKernel_zero,
  ``rlp_boundary_of_relativeExact,
  ``fibration_of_surjective_normalizedMooreComplex_map,
  ``rlp_boundary_of_normalizedMooreComplex,
  ``range_objX_arrow,
  ``chainRelAcyclic_truncLE'Map,
  ``truncLE'Map_f_succ_surjective,
  ``fibration_Γ_map,
  ``rlp_boundary_Γ_map,
  ``fiberComplex,
  ``pathComplex,
  ``pathDiagonal_pathFirst,
  ``cochainRelAcyclicLE_pathFirst,
  ``fibration_doldKanMap_fiberEndpoints,
  ``fibration_doldKanMap_pathEndpoints,
  ``rlp_boundary_doldKanMap_pathFirst,
  ``doldKanMap_pathDiagonal_pathFirst,
  ``fibration_doldKanMap_pathFirst,
  ``simplicialGeometricWeakEquivalences_doldKanMap_pathDiagonal,
  ``exists_boundary_extension_of_exact,
  ``addCommGrp_isPullback_iff,
  ``isPullback_of_f,
  ``isPullback_truncLE',
  ``prodComplexLift,
  ``prodComplexMap,
  ``fiberToPath,
  ``isPullback_fiberComplex,
  ``isPullback_fiberComplex_zero,
  ``isPullback_doldKanMap,
  ``isPullback_doldKanMap_fiberComplex,
  ``isPullback_doldKanMap_fiberComplex_zero,
  ``fibration_doldKanMap_fiberFst]
