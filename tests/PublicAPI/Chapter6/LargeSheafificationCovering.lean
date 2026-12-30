module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- LargeSheafificationCovering (HTT Lemma 6.3.5.28 (3))
example : List Lean.Name :=
  [``HigherToposTheory.LargeUniverseToposSheaves.smallFiberClass,
    ``HigherToposTheory.LargeUniverseToposSheaves.smallFiberClass_mk,
    ``HigherToposTheory.LargeUniverseToposSheaves.IsSmallFibered,
    ``HigherToposTheory.LargeUniverseToposSheaves.IsSmallFibered.comp,
    ``HigherToposTheory.LargeUniverseToposSheaves.IsSmallFibered.of_eq,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSmallFibered_homMk_iff,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSmallFibered_homMk_comp_homMk_iff,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSmallFibered_iff_of_isPullbackSquare,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSmallFibered_iff_hasEssentiallySmallValues_of_isPullbackSquare,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSmallFibered_comp_unit,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_of_hasEssentiallySmallFiberAt,
    ``HigherToposTheory.LargeUniverseToposSheaves.isPullbackSquare_comp_largeSheaves_ι,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSmallFibered_of_isColimitDiagram,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_of_isEffectiveEpimorphism,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSmallFibered_of_isEffectiveEpimorphism,
    ``HigherToposTheory.LargeUniverseToposSheaves.exists_comp_infinityMonoOver_of_isColimitDiagram,
    ``HigherToposTheory.LargeUniverseToposSheaves.exists_small_generatesUnderSmallColimits_ulift,
    ``HigherToposTheory.LargeUniverseToposSheaves.exists_comp_of_generatesUnderSmallColimits,
    ``HigherToposTheory.LargeUniverseToposSheaves.isIso_of_forall_comp_unit,
    ``HigherToposTheory.LargeUniverseToposSheaves.small_hom_smallToLargeSheaves,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSmallFibered_smallToLargeSheaves,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallFiberAt_sheafification]
