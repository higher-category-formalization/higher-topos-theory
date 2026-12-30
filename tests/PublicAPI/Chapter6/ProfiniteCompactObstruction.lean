module

import HigherToposTheory

/-!
# Root-import public API check for `HigherToposTheory.Chapter6.ProfiniteCompactObstruction`
-/

namespace ProfiniteCompactObstructionPublicAPITest

example : List Lean.Name :=
  [ ``HigherToposTheory.ProfiniteCompactObstruction.C2
  , ``HigherToposTheory.ProfiniteCompactObstruction.ProfiniteC2
  , ``HigherToposTheory.ProfiniteCompactObstruction.FiniteSite
  , ``HigherToposTheory.ProfiniteCompactObstruction.finiteTopology
  , ``HigherToposTheory.ProfiniteCompactObstruction.hasFiniteCovers_finiteTopology
  , ``HigherToposTheory.ProfiniteCompactObstruction.hasEnoughPoints_finiteTopology
  , ``HigherToposTheory.ProfiniteCompactObstruction.ContinuousProfiniteC2Set
  , ``HigherToposTheory.ProfiniteCompactObstruction.sheafEquivContinuousSet
  , ``HigherToposTheory.ProfiniteCompactObstruction.profiniteSheaves
  , ``HigherToposTheory.ProfiniteCompactObstruction.isInfinityTopos_profiniteSheaves
  , ``HigherToposTheory.ProfiniteCompactObstruction.isLocalic_profiniteSheaves
  , ``HigherToposTheory.ProfiniteCompactObstruction.internalZeroTruncationEquiv
  , ``HigherToposTheory.ProfiniteCompactObstruction.internalZeroTruncationEquivContinuousSet
  , ``HigherToposTheory.ProfiniteCompactObstruction.freeC2Space
  , ``HigherToposTheory.ProfiniteCompactObstruction.classifyingC2
  , ``HigherToposTheory.ProfiniteCompactObstruction.freeC2Skeleton
  , ``HigherToposTheory.ProfiniteCompactObstruction.classifyingC2Skeleton
  , ``HigherToposTheory.ProfiniteCompactObstruction.not_isZero_homology_classifyingC2_zmod2
  , ``HigherToposTheory.ProfiniteCompactObstruction.isZero_homology_classifyingC2Skeleton_zmod2
  , ``HigherToposTheory.ProfiniteCompactObstruction.isEmpty_equivariant_map_to_kanReplacement_skeleton
  , ``HigherToposTheory.ProfiniteCompactObstruction.isInitial_of_isCompactObject
  , ``HigherToposTheory.ProfiniteCompactObstruction.isCompactObject_iff_isInitial
  , ``HigherToposTheory.ProfiniteCompactObstruction.not_isCompactObject_of_isFinal
  , ``HigherToposTheory.ProfiniteCompactObstruction.not_isCompactlyGeneratedQuasicategory_profiniteSheaves
  ]

end ProfiniteCompactObstructionPublicAPITest
