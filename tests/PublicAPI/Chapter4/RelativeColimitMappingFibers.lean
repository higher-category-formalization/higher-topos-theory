module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- RelativeColimitMappingFibers (relative form of HTT Lemma 4.2.4.3)
example : List Lean.Name :=
  [``isPRelativeColimitDiagram_iff_hasSimplicialHomotopyInverse_relativeColimitFiberComparison,
    ``isPRelativeColimitDiagram_iff_colimitMappingSpaceComposition_of_baseFibers,
    ``trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_fibers,
    ``hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_mappingSpace,
    ``hasSimplicialHomotopyInverse_relativeColimitFiberComparison_of_isEmpty,
    ``rlp_monomorphisms_of_leftFibrations_of_rlp_vertexFiberMap]
