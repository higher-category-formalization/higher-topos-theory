module

import HigherToposTheory

/-!
# Public imports for the enriched projective model and coherent straightening
-/

open HigherToposTheory

example : List Lean.Name :=
  [``SimplicialPresheafDiagram.projectiveModelCategory,
    ``SimplicialPresheafDiagram.tensorMappingHomEquiv,
    ``coherentUnstraightening_rlp_monomorphisms,
    ``coherentStraighteningAdjoint_pointwiseEquivalence_iff,
    ``coherentStraighteningTensorMate_weakEquivalence,
    ``coherentUnstraightening_essentiallySurjective,
    ``coherentUnstraighteningEnrichedFunctor_map_weakEquivalence,
    ``coherentUnstraightening_rightFibration_equivalence,
    ``coherentUnstraighteningRightFibrationFunctor,
    ``coherentUnstraighteningRightFibrationFunctor_isEquivalence,
    ``exists_coherentStraighteningQuillenEquivalence_id]

open CategoryTheory
open scoped SimplicialUnstraightening

example {S : SSet} (F G : ProjectivelyBifibrantCoherentDiagrams S) :
    (coherentUnstraighteningRightFibrationFunctor S).map F G =
      (coherentUnstraighteningEnrichedFunctor (𝟙 (coherentRealization.obj S))).map F.val G.val :=
  rfl
