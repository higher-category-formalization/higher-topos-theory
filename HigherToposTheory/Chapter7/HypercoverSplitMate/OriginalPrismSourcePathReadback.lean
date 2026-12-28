module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import all HigherToposTheory.Chapter3.CatInfinityTriangles

/-! The evaluated source side has the whole simplex of the original
strict marked refinement path, including its endpoint identification. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 750000 in
private theorem originalPrismSourcePath_readback
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
    (K : KanCat.{u}) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
    (v : b.obj.left ⟶ constantCoefficient K.obj) :
    (prismSourceMove (K := K) r (originalComparisonStagePoint K b v)).edge =
      (originalSourceRefinementPath K r v).edge := by
  let t := originalSourceConeTriangle K r
  let p := originalComparisonStagePoint K b v
  refine (specifiedTriangleHomotopy_evaluation t p).trans ?_
  refine Eq.trans ?_ (Edge.ofEq_edge (SliceClassification.homEdge (sourceRefinementHomotopy K r) p) rfl
    (congrArg ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌))
      (originalStageRefinement_point K r v))).symm
  refine Eq.trans ?_ (edge_map_evalAtVertex (sourceRefinementHomotopy K r) p)
  apply congrArg ((evalAtVertex p _).app (op ⦋1⦌))
  let f := (spacesHom (originalComponentLeg K b)).hom
  let g := (spacesHom (sourceStageRefinement K r) ≫ spacesHom (originalComponentLeg K a)).hom
  let hf := (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ f).symm
  let hg := (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ g).symm
  let w := triangleMappingEdge t.simplex t.d₂ t.d₀ t.d₁
  let e := Edge.mk w.val (w.property.1.trans (kanPoint_eq_functionSpaceVertex (spacesHom (originalComponentLeg K b))))
    (w.property.2.1.trans (kanPoint_eq_functionSpaceVertex
      (spacesHom (sourceStageRefinement K r) ≫ spacesHom (originalComponentLeg K a))))
  let e' : Edge ((functorSimplicialSetVertexEquiv _ _).symm f)
      ((functorSimplicialSetVertexEquiv _ _).symm g) :=
    (Equiv.cast (show _ = _ by rw [hf, hg])) e
  have he : e'.edge = w.val := catInfinity.cast_edge_eq hf hg e
  have native : (sourceRefinementHomotopy K r) = functorSimplicialSetEdgeEquiv f g e' := by
    change functorSimplicialSetEdgeEquiv f g (Eq.mpr _ (Eq.mpr _ e)) =
      functorSimplicialSetEdgeEquiv f g e'
    apply congrArg (functorSimplicialSetEdgeEquiv f g)
    simp only [e', Equiv.cast_apply, eq_mpr_eq_cast, cast_cast]
  exact he.symm.trans
    ((congrArg Edge.edge ((functorSimplicialSetEdgeEquiv f g).symm_apply_apply e')).symm.trans
      (congrArg (fun h => ((functorSimplicialSetEdgeEquiv f g).symm h).edge) native.symm))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
