module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- LargeSheafification (HTT Lemma 6.3.5.28 (1), (2))
example : List Lean.Name :=
  [``HigherToposTheory.LargeUniverseToposSheaves.smallColimitDiagrams,
    ``HigherToposTheory.LargeUniverseToposSheaves.small_smallColimitDiagrams,
    ``HigherToposTheory.LargeUniverseToposSheaves.isLocal_iff_preservesSmallLimits,
    ``HigherToposTheory.LargeUniverseToposSheaves.exists_leftAdjoint_largeSheaves_ι,
    ``HigherToposTheory.LargeUniverseToposSheaves.exists_leftExact_leftAdjoint_largeSheaves_ι,
    ``HigherToposTheory.LargeUniverseToposSheaves.presheafValue,
    ``HigherToposTheory.LargeUniverseToposSheaves.HasEssentiallySmallValues,
    ``HigherToposTheory.LargeUniverseToposSheaves.HasEssentiallySmallValues.of_iso,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_printedYonedaEmbedding,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_sheafification]
