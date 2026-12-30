module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- LargeSheafificationFibers (fiber calculus for HTT Lemma 6.3.5.28 (3))
example : List Lean.Name :=
  [``HigherToposTheory.IsEssentiallySmallSpace.of_we,
    ``HigherToposTheory.IsEssentiallySmallSpace.of_we',
    ``HigherToposTheory.isEssentiallySmallSpace_iff_of_we,
    ``HigherToposTheory.isEssentiallySmallSpace_iff_of_iso,
    ``HigherToposTheory.isEssentiallySmallSpace_of_fibration,
    ``HigherToposTheory.isEssentiallySmallSpace_fiber_of_fibration,
    ``HigherToposTheory.isEssentiallySmallSpace_pullback_of_fibration,
    ``HigherToposTheory.HasEssentiallySmallFiberAt,
    ``HigherToposTheory.hasEssentiallySmallFiberAt_iff_exists,
    ``HigherToposTheory.hasEssentiallySmallFiberAt_iff_of_fibration,
    ``HigherToposTheory.hasEssentiallySmallFiberAt_iff_of_replacement,
    ``HigherToposTheory.hasEssentiallySmallFiberAt_iff_of_edge,
    ``HigherToposTheory.hasEssentiallySmallFiberAt_iff_of_homotopySquare,
    ``HigherToposTheory.hasEssentiallySmallFiberAt_iff_of_homotopy,
    ``HigherToposTheory.isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt,
    ``HigherToposTheory.hasEssentiallySmallFiberAt_of_isEssentiallySmallSpace,
    ``HigherToposTheory.isEssentiallySmallSpace_pullback_of_hasEssentiallySmallFiberAt,
    ``HigherToposTheory.IsPullbackSquare.exists_isIso_homMk_comp_eq,
    ``HigherToposTheory.IsPullbackSquare.hasEssentiallySmallFiberAt_iff,
    ``HigherToposTheory.isEssentiallySmallSpace_source_of_hasEssentiallySmallFiberAt,
    ``HigherToposTheory.hasEssentiallySmallFiberAt_spacesHom,
    ``HigherToposTheory.IsPullbackSquare.isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt,
    ``HigherToposTheory.hasEssentiallyCardinalSmallFibers_univ_iff_forall_hasEssentiallySmallFiberAt]
