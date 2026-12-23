module

import HigherToposTheory

/-! The shifted squares of a Čech nerve are available through the Book root, and the index
functors unfold for a public caller. -/

open CategoryTheory Limits HigherToposTheory CechShiftedSquares
open scoped Simplicial

universe u

example {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) :
    shiftConeFunctor g = coneToSquarePoset ⋙ squarePosetToProd ⋙ shiftSquareFunctor g := rfl

example {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (g : a ⟶ b) :
    shiftSquareFunctor g =
      (𝟭 (ULift.{u} (Fin 2))).prod (edgeFunctor g) ⋙
        Functor.uncurry.obj augmentedShiftArrowCurried := rfl

/-- The cone point of `Δ⁰ ⋆ N(FaceCospan)` goes to `(0, 0)` and the corner of the cospan to
`(1, 1)`. -/
example : coneSquarePoint.{u} (Join.left (ULift.up 0)) = (0, 0) := rfl

example : coneSquarePoint.{u} (Join.right (AsSmall.up.obj WalkingCospan.one)) = (1, 1) := rfl

example (n : ℕ) : (lastVertexEdge.{u} n).unop.down =
    WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) := rfl

example : List Lean.Name :=
  [``isCartesianEdge_mk₁_comp_iff_augmentedEdgeToEmpty_comp,
    ``edgeFunctor, ``yonedaEquiv_symm_mk₁, ``shiftSquareFunctor,
    ``whiskerLeft_comp_augmentedShiftArrow, ``squarePosetToProd,
    ``tensorHom_isoNerve_comp_nerveProdComparison, ``coneSquarePoint, ``coneSquarePoint_le,
    ``coneToSquarePoset, ``shiftConeFunctor, ``initialFace, ``lastEdgeFace,
    ``castSucc_last_mem_initialFace, ``castSucc_last_mem_lastEdgeFace,
    ``initialFace_union_lastEdgeFace, ``initialFace_inter_lastEdgeFace, ``card_initialFace,
    ``card_lastEdgeFace, ``lastVertexEdge, ``isCartesianEdge_shiftedSquare_zero,
    ``isCartesianEdge_shiftedSquare_lastVertexEdge,
    ``AugmentedSimplicialObjectIn.isCartesianEdge_decalageTransformation_of_isCechNerve,
    ``AugmentedSimplicialObjectIn.isCartesianTransformation_decalageTransformation_of_isCechNerve,
    ``CechTruncation.isTruncation_of_isCechNerveOf]
