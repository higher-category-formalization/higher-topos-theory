module

import HigherToposTheory.Chapter5.PrecompositionTransport
import HigherToposTheory.Chapter7.InfinityToposHypercompleteMorphisms

/-!
A `module` import of `HigherToposTheory.Chapter7.InfinityToposHypercompleteMorphisms` exposes
hypercomplete morphisms, their closure properties and their descent.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``isIso_nativePrecomposition_comp_iff_of_isFullyFaithful,
    ``isIso_nativePrecomposition_comp_iff_of_trivialKanFibrations,
    ``IsQuasicategoryLeftAdjoint.isIso_nativePrecomposition_comp_iff,
    ``hypercompleteEdges, ``IsHypercompleteMorphism,
    ``isHypercompleteMorphism_iff_forall_isIso,
    ``isHypercompleteMorphism_iff_mem_hypercompletion,
    ``mem_hypercompletion_iff_isHypercompleteMorphism,
    ``isHypercompleteMorphism_of_isIso, ``isHypercompleteMorphism_iff_of_homMk_comp_eq,
    ``mem_hypercompleteEdges_of_isEdgeRetract, ``mem_hypercompleteEdges_of_isLimitDiagram,
    ``IsPullbackSquare.isHypercompleteMorphism_left,
    ``isIso_homMk_of_isNConnective_top_of_isHypercompleteMorphism,
    ``ConnectivityAmbient.isHypercompleteMorphism_of_isTruncatedMorphism,
    ``exists_infinityConnective_hypercomplete_iff,
    ``ConnectivityAmbient.isFactorizationSystem_infinityConnective_hypercomplete_iff,
    ``isFactorizationSystem_infinityConnective_hypercomplete_of_hypercompletion_eq_top,
    ``IsRightFibration.isHypercompleteMorphism_map_iff,
    ``isHypercompleteMorphism_map_sliceProjection_iff,
    ``ConnectivityAmbient.isHypercompleteMorphism_iff_of_isPullbackSquare,
    ``ConnectivityAmbient.isHypercompleteMorphism_iff_of_coproduct,
    ``IsInfinityTopos.isHypercompleteMorphism_iff_mem_hypercompletion,
    ``IsInfinityTopos.isHypercompleteMorphism_iff_of_isPullbackSquare,
    ``IsInfinityTopos.isHypercompleteMorphism_iff_of_coproduct,
    ``IsInfinityTopos.isSaturated_connectiveEdges,
    ``IsInfinityTopos.isFactorizationSystem_infinityConnective_hypercomplete_iff]
