module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- LargeSheafificationLiftable (liftable points and locality for HTT Lemma 6.3.5.28 (3))
example : List Lean.Name :=
  [``HigherToposTheory.LargeUniverseToposSheaves.isPullbackSquare_comp_evalAtVertex,
    ``HigherToposTheory.LargeUniverseToposSheaves.exists_isPullbackSquare_printedPresheaves,
    ``HigherToposTheory.LargeUniverseToposSheaves.isLeftExact_of_isQuasicategoryLeftAdjoint_largeSheaves,
    ``HigherToposTheory.LargeUniverseToposSheaves.isPullbackSquare_comp_sheafification_evalAtVertex,
    ``HigherToposTheory.LargeUniverseToposSheaves.presheafValue_eq,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_iff,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_of_isPullbackSquare,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallFiberAt_kanValueMap_of_smallValues,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_of_isPullbackSquare_of_smallValues,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallFiberAt_sheafification_of_smallValues,
    ``HigherToposTheory.IsSquareWithSides.mapπ₀_spacesHom,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallFiberAt_iff_of_π₀_mk_eq,
    ``HigherToposTheory.LargeUniverseToposSheaves.cylinderComponent,
    ``HigherToposTheory.LargeUniverseToposSheaves.yonedaEquiv_symm_cylinderComponent_edge,
    ``HigherToposTheory.LargeUniverseToposSheaves.isSquareWithSides_cylinder,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallFiberAt_sheafification_cylinderComponent,
    ``HigherToposTheory.LargeUniverseToposSheaves.isEssentiallySmallSpace_colimitConeApex,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_colimitConeApex,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_colimitConeApex_largeSheaves,
    ``HigherToposTheory.LargeUniverseToposSheaves.hasEssentiallySmallValues_of_isCartesianTransformation]
