module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedRefinementStrictSides
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalStrictPointedRefinementTrack
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-! The exact marked refinement on the pointed colimit diagram has
the original completed precomposition and an identity pointing class. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HypercoverIndex CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) {j k : MarkedSource a} (f : j ⟶ k)

private abbrev originalMarkedPointedVertexFamily :=
  ∀ i : MarkedSource a,
    (colimitConeDiagram (sourcePointedRightCone K a v l)).app (op ⦋0⦌) (strictMarkVertex a i) =
      kanPointVertex (pointHom (Y := markedWithApex_value K a (.inl i)) (originalStrictMarkPoint K a v i))

private abbrev originalMarkedPointedRefinement (hv : originalMarkedPointedVertexFamily K a v l) :=
  (originalMarkedPointedBaseEdge K a v l f).ofEq (hv k) (hv j)

private abbrev originalMarkedPointedRefinementSimplex :=
  SSet.yonedaEquiv (originalMarkedRefinementTetrahedron K a v l f)

private theorem originalMarkedPointedRefinement_face_zero :
    spaces.{u+1}.δ 0 (originalMarkedPointedRefinementSimplex K a v l f) =
      (largeStrictDiagram K).app (op ⦋2⦌) (refinementPair f.hom.left k.obj.hom) := by
  rw [originalMarkedPointedRefinementSimplex, ← stdSimplex.yonedaEquiv_δ_comp, originalMarkedRefinement_lower,
    SSet.yonedaEquiv_comp, originalStrictMarkRefinementTriangle]

private theorem originalMarkedPointedRefinement_face_one (hv : originalMarkedPointedVertexFamily K a v l) :
    spaces.{u+1}.δ 1 (originalMarkedPointedRefinementSimplex K a v l f) =
      originalPointedEdgeKanTriangle (originalMarkedPointedRefinement K a v l f hv).edge := by
  rw [originalMarkedPointedRefinementSimplex, ← stdSimplex.yonedaEquiv_δ_comp, originalMarkedRefinement_upper]
  rfl

/-- The upper pointing triangle projects to exactly the original
completed strict stage refinement. -/
theorem originalMarkedPointedRefinement_map (hv : originalMarkedPointedVertexFamily K a v l) :
    originalPointedEdgeKanMap (originalMarkedPointedRefinement K a v l f hv) =
      spacesHom (sourceStageRefinement K f.hom.left) := by
  let e := originalMarkedPointedRefinement K a v l f hv
  let T := originalMarkedPointedRefinementSimplex K a v l f
  have he := (originalPointedEdgeKanTriangle_faces e).1
  have hδ : spaces.{u+1}.δ (0 : Fin 3) (spaces.{u+1}.δ (1 : Fin 4) T) =
      spaces.{u+1}.δ (0 : Fin 3) (spaces.{u+1}.δ (0 : Fin 4) T) :=
    (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ_self (X := spaces.{u+1}) (i := (0 : Fin 3))) T).symm
  have hf : spaces.{u+1}.δ (0 : Fin 3) (spaces.{u+1}.δ (0 : Fin 4) T) =
      (sourceStageRefinement K f.hom.left).edge := by
    rw [originalMarkedPointedRefinement_face_zero, ← SSet.δ_naturality_apply, refinementPair_face, ite_eq_left rfl]
    rfl
  have hF := presheaves.spacesEdgeOfHom_spacesHom_edge (sourceStageRefinement K f.hom.left)
  have hE := congrArg (spaces.{u+1}.δ (0 : Fin 3)) (originalMarkedPointedRefinement_face_one K a v l f hv)
  have hh := he.symm.trans (hE.symm.trans (hδ.trans (hf.trans hF.symm)))
  have hg := congrArg spacesHom (Edge.ext hh)
  exact (spacesHom_spacesEdgeOfHom _).symm.trans (hg.trans (spacesHom_spacesEdgeOfHom _))

/-- After evaluating at the exact original point, the whole
pointing track of a strict marked refinement has identity class. -/
theorem originalMarkedPointedRefinement_track (hv : originalMarkedPointedVertexFamily K a v l)
    (hl : exactMarkedTriangleFamily K a v l) :
    let B := markedWithApex_value K a (.inl j)
    ∃ (z : B.obj _⦋0⦌) (t : Edge z z),
      originalPointedEdgeInterval (originalMarkedPointedRefinement K a v l f hv) ≫
        evalAtVertex (K := onePointSpace.{u+1}.obj) PUnit.unit B.obj =
        SSet.yonedaEquiv.symm t.edge ∧ homMk t = 𝟙 (HomotopyCategory.mk z) := by
  intro B
  let T := originalMarkedPointedRefinementSimplex K a v l f
  let f₂ := spacesTriangleOfHom (actualSourceStagePointMap K a v) (spacesHom (sourceStageRefinement K j.obj.hom))
  let f₃ := spacesTriangleOfHom (actualSourceStagePointMap K a v) (spacesHom (sourceStageRefinement K k.obj.hom))
  obtain ⟨h₂, h₃⟩ := originalMarkedRefinement_strict_sides K a v l f hl
  have h (i : Fin 4) (s : spaces.{u+1} _⦋2⦌)
      (hs : stdSimplex.δ i ≫ originalMarkedRefinementTetrahedron K a v l f = SSet.yonedaEquiv.symm s) :
      spaces.{u+1}.δ i T = s :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hs).trans (Equiv.apply_symm_apply _ _))
  have hf₂ := h 2 f₂.simplex h₂
  have hf₃ := h 3 f₃.simplex h₃
  have hP : T.obj (node 0) = onePointSpace.{u+1} :=
    congrArg (fun s : spaces.{u+1} _⦋2⦌ => s.obj (node 0)) hf₃
  have hB : T.obj (node 3) = B :=
    congrArg (fun s : spaces.{u+1} _⦋2⦌ => s.obj (node 2)) hf₂
  have hA : ∃ z, (spaces.{u+1}.δ 0 T).map (node 0) (node 2) = SSet.const z := by
    obtain ⟨d, hd⟩ := refinementPair_value_strict f.hom.left k.obj.hom K
    rw [originalMarkedPointedRefinement_face_zero, hd]
    exact ordinaryTriangle_map_const d
  have hC : ∃ z, (spaces.{u+1}.δ 2 T).map (node 0) (node 2) = SSet.const z :=
    hf₂.symm ▸ strictTriangleMap_const _ _
  have hD : ∃ z, (spaces.{u+1}.δ 3 T).map (node 0) (node 2) = SSet.const z :=
    hf₃.symm ▸ strictTriangleMap_const _ _
  exact originalStrictPointedRefinementTrack (originalMarkedPointedRefinement K a v l f hv) T hP hB
    (originalMarkedPointedRefinement_face_one K a v l f hv).symm hA hC hD

end
end HigherToposTheory.HoyoisEquivalenceRecognition
