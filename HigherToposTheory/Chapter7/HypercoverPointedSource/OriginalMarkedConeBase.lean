module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedRightCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeVertex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter5.PointedRefinementReadback
import all HigherToposTheory.Chapter5.AccessibleLocalizations

/-! The base of the pointed marked cone enters the original source cone
by the original marked arrows. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

theorem markedRightCone_diagram {I : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ I) :
    simplicialRightConeDiagram.app (V x) ≫ markedRightCone x =
      simplicialUndercategoryPostcomp x (simplicialRightConeDiagram.app I) := by
  let P : SSet.{u} := Δ[0]
  let S := V x
  let Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  let E := (simplicialUndercategoryHomEquiv x S (𝟙 S)).val
  apply (simplicialUndercategoryHomEquiv (coneMark x) S).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality]
  have h : (simplicialUndercategoryHomEquiv (coneMark x) (simplicialRightCone S) (markedRightCone x)).val =
      (A x).inv ≫ Jn.map (E ×ₘ 𝟙 P) :=
    congrArg Subtype.val ((simplicialUndercategoryHomEquiv (coneMark x) (simplicialRightCone S)).apply_symm_apply _)
  rw [h, ← Category.assoc]
  let aIso := simplicialJoinAssociator P S P
  let j₀ := LeanFormalizations.Quasicategories.simplicialJoinInl
    (LeanFormalizations.Quasicategories.simplicialJoin P S) P
  let j₁ := LeanFormalizations.Quasicategories.simplicialJoinInl S P
  have hA : Jn.map (𝟙 P ×ₘ j₁) ≫ aIso.inv = j₀ :=
    ((Iso.eq_comp_inv aIso).2 (simplicialJoinInl_comp_associator P S P)).symm
  change (Jn.map (𝟙 P ×ₘ j₁) ≫ aIso.inv) ≫ Jn.map (E ×ₘ 𝟙 P) = _
  rw [hA]
  change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ Jn.map (E ×ₘ 𝟙 P) = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]
  have hpost := simplicialUndercategoryHomEquiv_postcomp x (simplicialRightConeDiagram.app I) (𝟙 S)
  rw [Category.id_comp] at hpost
  exact hpost.symm

open HoyoisLocalizedComparison HypercoverIndex CoherentPointedReindexing

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))

private abbrev originalMarkedConeBaseMap :=
  simplicialRightConeDiagram.app (coherentMarkedSlice a) ≫
    markedRightCone (SSet.const (originalLiftedStage a))

private abbrev originalMarkedConeBaseVertex (j : MarkedSource a) :=
  (originalMarkedConeBaseMap a).app (op ⦋0⦌) (strictMarkVertex a j)

theorem originalMarkedConeBase_readback (j : MarkedSource a) :
    (simplicialUndercategoryHomEquiv (qVertex a) Δ[0]
      (SSet.const (originalMarkedConeBaseVertex a j))).val ≫ sourceCone K =
      kanEdgeJoin (spacesHom (sourceStageRefinement K j.obj.hom)) := by
  let x : (Δ[0] : SSet.{u+2}) ⟶ largeComparisonIndex J X := SSet.const (originalLiftedStage a)
  let e := sourceRefinement j.obj.hom
  change (simplicialUndercategoryHomEquiv (qVertex a) Δ[0]
    (SSet.const ((originalMarkedConeBaseMap a).app (op ⦋0⦌) (strictMarkVertex a j)))).val ≫ _ = _
  rw [← SSet.const_comp]
  change (simplicialUndercategoryHomEquiv (qVertex a) Δ[0]
    (SSet.const (strictMarkVertex a j) ≫ simplicialRightConeDiagram.app (coherentMarkedSlice a) ≫
      markedRightCone x)).val ≫ _ = _
  rw [markedRightCone_diagram, simplicialUndercategoryHomEquiv_postcomp, Category.assoc]
  change _ ≫ colimitConeDiagram (sourceCone K) = _
  rw [sourceCone_base]
  change (simplicialUndercategoryHomEquiv x Δ[0] (SSet.const (strictMarkVertex a j))).val ≫
    largeStrictDiagram K = _
  have h : strictMarkVertex a j = underVertexOfEdge e := strictMarkedSourceSlice_vertex a j
  rw [h, ← SSet.yonedaEquiv_symm_zero (underVertexOfEdge e)]
  dsimp only [underVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, kanEdgeJoin, Category.assoc,
    SSet.yonedaEquiv_symm_comp]
  refine congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) (congrArg SSet.yonedaEquiv.symm ?_)
  let E := e.map (largeStrictDiagram K)
  exact (edge_eq_of_hom E.edge (congrArg spaces.vertexEquiv E.src_eq.symm)
    (congrArg spaces.vertexEquiv E.tgt_eq)).symm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
