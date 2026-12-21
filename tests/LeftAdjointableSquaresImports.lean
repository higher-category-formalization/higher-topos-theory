module

import HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Narrow-import smoke test for `HigherToposTheory.Chapter7.LeftAdjointableSquares`

Verifies that importing only `HigherToposTheory.Chapter7.LeftAdjointableSquares` exposes every
public definition and theorem for HTT Definitions 7.3.1.1–7.3.1.2 and Remark 7.3.1.3.
-/

open HigherToposTheory.LeftAdjointableSquares

example : List Lean.Name :=
  [ ``pushPullTransformation,
    ``pushPullTransformation_app,
    ``isIso_pushPullTransformation_iff_of_adjunctions,
    ``IsLeftAdjointable,
    ``isLeftAdjointable_iff_isIso_pushPullTransformation,
    ``isLeftAdjointable_refl,
    ``isLeftAdjointable_of_isEquivalence,
    ``isLeftAdjointable_horizontalComp,
    ``isLeftAdjointable_verticalComp,
    ``mapHomotopyCategory_comp_eq,
    ``IsLeftAdjointableSquare,
    ``homotopyVertexEdge,
    ``homotopyVertexEdge_edge,
    ``homotopyCategoryNatTransOfHomotopy,
    ``homotopyCategoryNatIsoOfEquivalenceHomotopy,
    ``IsLeftAdjointableHomotopySquare,
    ``fiberIncl,
    ``fiberMap,
    ``fiberMap_comp_fst,
    ``cartesianFunctor,
    ``correspondenceComparison,
    ``isIso_correspondenceComparison_iff_preserves_cartesian,
    ``correspondenceNatIso,
    ``cocartesianFunctor,
    ``correspondenceAdjunction,
    ``isLeftAdjointable_correspondenceNatIso_iff_preserves_cocartesian ]
