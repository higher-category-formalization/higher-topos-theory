module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedEdgeStrictification
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegForwardPath
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-! Identify the pointed leg of the one lifted marked cone with its
exact original projection and its native upper pointing triangle. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex HoyoisLocalizedComparison CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (j : MarkedSource a)

private abbrev originalMarkedPointedLeg (hA : colimitConeApex (sourcePointedRightCone K a v l) =
    kanPointVertex (pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)) (sourceApexPoint K a v)))
    (hJ : (colimitConeDiagram (sourcePointedRightCone K a v l)).app (op ⦋0⦌) (strictMarkVertex a j) =
      kanPointVertex (pointHom (Y := markedWithApex_value K a (.inl j)) (originalStrictMarkPoint K a v j))) :=
  (colimitConeLeg (sourcePointedRightCone K a v l) (strictMarkVertex a j)).ofEq hJ hA

/-- The classifier of the actual pointed marked leg is the entire
upper face of its existing native tetrahedron. -/
theorem originalMarkedPointedLeg_triangle
    (hA : colimitConeApex (sourcePointedRightCone K a v l) =
      kanPointVertex (pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)) (sourceApexPoint K a v)))
    (hJ : (colimitConeDiagram (sourcePointedRightCone K a v l)).app (op ⦋0⦌) (strictMarkVertex a j) =
      kanPointVertex (pointHom (Y := markedWithApex_value K a (.inl j)) (originalStrictMarkPoint K a v j))) :
    originalPointedEdgeKanTriangle (originalMarkedPointedLeg K a v l j hA hJ).edge =
      spaces.{u+1}.δ (1 : Fin 4) (legTet K a v l j) := by
  have h := originalMarkedLegTetrahedron_upper K a v l j
  rw [markedLegChart_std] at h
  have hm : SSet.yonedaEquiv.symm (originalMarkedPointedLeg K a v l j hA hJ).edge =
      coneLegChart (strictMarkVertex a j) ≫ sourcePointedRightCone K a v l := by
    exact (congrArg SSet.yonedaEquiv.symm (colimitConeLeg_edge
      (sourcePointedRightCone K a v l) (strictMarkVertex a j))).trans (Equiv.symm_apply_apply _ _)
  change SSet.yonedaEquiv (pointedJoinedTriangle (originalMarkedPointedLeg K a v l j hA hJ).edge) = _
  rw [← stdSimplex.yonedaEquiv_δ_comp, h]
  exact congrArg SSet.yonedaEquiv (congrArg (fun f =>
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+2} 0 1).inv ≫
      (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[1] f).val) hm)

/-- The exact projected map of this pointed marked leg is the given
original leg on the completed source stage. -/
theorem originalMarkedPointedLeg_map
    (hA : colimitConeApex (sourcePointedRightCone K a v l) =
      kanPointVertex (pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)) (sourceApexPoint K a v)))
    (hJ : (colimitConeDiagram (sourcePointedRightCone K a v l)).app (op ⦋0⦌) (strictMarkVertex a j) =
      kanPointVertex (pointHom (Y := markedWithApex_value K a (.inl j)) (originalStrictMarkPoint K a v j))) :
    originalPointedEdgeKanMap (originalMarkedPointedLeg K a v l j hA hJ) =
      spacesHom (originalComponentLeg K j.obj.left) := by
  let e := originalMarkedPointedLeg K a v l j hA hJ
  let T := legTet K a v l j
  have he := (originalPointedEdgeKanTriangle_faces e).1
  rw [originalMarkedPointedLeg_triangle] at he
  have hδ : spaces.{u+1}.δ (0 : Fin 3) (spaces.{u+1}.δ (1 : Fin 4) T) =
      spaces.{u+1}.δ (0 : Fin 3) (spaces.{u+1}.δ (0 : Fin 4) T) :=
    (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ_self (X := spaces.{u+1}) (i := (0 : Fin 3))) T).symm
  have hf := (congrArg (spaces.{u+1}.δ (0 : Fin 3)) (legTet_lower K a v l j)).trans
    (originalSourceConeTriangle K j.obj.hom).d₀
  have hF := presheaves.spacesEdgeOfHom_spacesHom_edge (originalComponentLeg K j.obj.left)
  have hh := he.symm.trans (hδ.trans (hf.trans hF.symm))
  have hg := congrArg spacesHom (Edge.ext hh)
  exact (spacesHom_spacesEdgeOfHom _).symm.trans (hg.trans (spacesHom_spacesEdgeOfHom _))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
