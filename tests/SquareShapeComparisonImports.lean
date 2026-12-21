module

import HigherToposTheory

/-! The comparison of the three encodings of a pullback square is available through the Book
root, and the shape isomorphism unfolds for a public caller. -/

open CategoryTheory HigherToposTheory

universe u

example : faceSquareShapeIso.{u} =
    simplicialJoinBifunctor.mapIso
      ((Iso.refl (SSet.stdSimplex.obj (SimplexCategory.mk 0))).prod nerveFaceCospanIsoHorn) ≪≫
      horn22LeftConeIsoSquare := rfl

example : List Lean.Name :=
  [``SquareShapeComparison.faceCospanPoint, ``SquareShapeComparison.faceCospanPoint_le,
    ``SquareShapeComparison.faceCospanToCospanPoset, ``SquareShapeComparison.cospanPointObj,
    ``SquareShapeComparison.toOne, ``SquareShapeComparison.cospanPoset_eq_of_le,
    ``SquareShapeComparison.cospanPointHom, ``SquareShapeComparison.cospanPosetToFaceCospan,
    ``SquareShapeComparison.nerveFaceCospanIsoCospanPoset, ``nerveFaceCospanIsoHorn,
    ``faceSquareShapeIso, ``isLimitDiagram_faceSquareShapeIso_iff,
    ``isLimitDiagram_iff_isPullbackSquare, ``squareShapeVertex, ``faceSquareShapeIso_hom_corner,
    ``faceSquareShapeIso_inv_squareShapeVertex_one_one, ``isLeftExactAt_iff_isPullbackSquare,
    ``horn22LeftConeIsoSquare_hom_eq, ``arrowCoherentSquare_eq_horn22LeftConeIsoSquare,
    ``isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    ``isCartesianEdge_arrowTarget_iff_isLimitDiagram_faceSquareShapeIso]
