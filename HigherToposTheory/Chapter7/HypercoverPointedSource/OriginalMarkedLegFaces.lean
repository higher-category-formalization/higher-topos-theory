module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedConeLegTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedCone
import all HigherToposTheory.Chapter5.PointedRefinementReadback

/-! Coordinates of all four faces of the joined tetrahedron at a
marked pointed cone leg. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open CoherentPointedReindexing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

private abbrev P := (Δ[0] : SSet.{u})
private abbrev Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}

private def markedLegChartIso : (Δ[2] : SSet.{u}) ≅ Jn.{u}.obj (P.{u}, Δ[1]) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).symm ≪≫
    Jn.mapIso (Iso.prod (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).symm (Iso.refl P)) ≪≫
    simplicialJoinAssociator P P P ≪≫ Jn.mapIso (Iso.prod (Iso.refl P) (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0))

private theorem markedLegChart_std :
    markedLegChart.{u} = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1
  let E := markedLegChartIso.{u}
  change E.hom = e.inv
  let p := SSet.stdSimplex.preimage (E.hom ≫ e.hom)
  have hp : SSet.stdSimplex.map p = E.hom ≫ e.hom := SSet.stdSimplex.map_preimage _
  let : IsIso (SSet.stdSimplex.map p) := hp.symm ▸ inferInstanceAs (IsIso (E.hom ≫ e.hom))
  let : IsIso p := isIso_of_reflects_iso p SSet.stdSimplex
  apply (cancel_mono e.hom).1
  rw [← hp, SimplexCategory.eq_id_of_isIso p, CategoryTheory.Functor.map_id, Iso.inv_hom_id]

private abbrev markedTetraLegChart :
    (Δ[3] : SSet.{u}) ⟶ Jn.{u}.obj (Jn.{u}.obj (P.{u}, P.{u}), Δ[1]) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 1).inv ≫ Jn.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 (Δ[1] : SSet.{u}))

private abbrev firstTwoFace (i : Fin 2) : Fin 4 := i.castSucc.castSucc
private abbrev lastTwoFace (i : Fin 2) : Fin 4 := i.succ.succ

private theorem markedTetraLegChart_first (i : Fin 2) :
    stdSimplex.δ (firstTwoFace i) ≫ markedTetraLegChart.{u} =
      markedLegChart.{u} ≫ Jn.map ((stdSimplex.δ i ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv) ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋1⦌)
  have hi : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋1⦌) =
      SimplexCategory.δ (firstTwoFace i) := by fin_cases i <;> decide
  rw [CategoryTheory.Functor.map_id, hi] at h
  have h' : stdSimplex.δ (firstTwoFace i) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 1).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫ Jn.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
    apply (Iso.comp_inv_eq (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 1)).2
    rw [Category.assoc]
    exact ((congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫ ·) h).trans (Iso.inv_hom_id_assoc _ _)).symm
  rw [markedLegChart_std]
  change stdSimplex.δ (firstTwoFace i) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 1).inv ≫
      Jn.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 (Δ[1] : SSet.{u})) = _
  rw [← Category.assoc, h', Category.assoc, ← Jn.map_comp, prod_comp, Category.id_comp]

private theorem markedTetraLegChart_last (i : Fin 2) :
    stdSimplex.δ (lastTwoFace i) ≫ markedTetraLegChart.{u} =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
        Jn.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 P.{u}) ≫
        Jn.map (𝟙 (Jn.obj (P.{u}, P.{u})) ×ₘ stdSimplex.δ i) := by
  have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋1⦌) (SimplexCategory.δ i)
  have hi : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋1⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ (lastTwoFace i) := by fin_cases i <;> decide
  rw [CategoryTheory.Functor.map_id, hi] at h
  have h' : stdSimplex.δ (lastTwoFace i) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 1).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ Jn.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
    apply (Iso.comp_inv_eq (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 1)).2
    rw [Category.assoc]
    exact ((congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ ·) h).trans (Iso.inv_hom_id_assoc _ _)).symm
  change stdSimplex.δ (lastTwoFace i) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 1).inv ≫
      Jn.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 (Δ[1] : SSet.{u})) = _
  rw [← Category.assoc, h', Category.assoc, ← Jn.map_comp, ← Jn.map_comp]
  let e := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv
  let d := stdSimplex.δ i
  have hp : (𝟙 (Δ[1] : SSet.{u}) ×ₘ d) ≫ (e ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
      (e ×ₘ 𝟙 P.{u}) ≫ (𝟙 (Jn.obj (P.{u}, P.{u})) ×ₘ d) :=
    Prod.ext ((Category.id_comp e).trans (Category.comp_id e).symm)
      ((Category.comp_id d).trans (Category.id_comp d).symm)
  exact congrArg (fun f => (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ Jn.map f) hp

private def strictTriangleChartInv :
    (Δ[2] : SSet.{u}) ⟶ Jn.{u}.obj (Jn.{u}.obj (P.{u}, P.{u}), P.{u}) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ Jn.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 P)

private theorem strictTriangleChart_inv_hom :
    strictTriangleChartInv.{u} ≫ triangleChart.{u} = 𝟙 _ := by
  change ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ Jn.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 P)) ≫
    Jn.map ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 P) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom = _
  rw [Category.assoc, ← Jn.map_comp_assoc]
  have hp : ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 P.{u}) ≫
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 P.{u}) =
      𝟙 ((Δ[1] : SSet.{u}), P.{u}) :=
    Prod.ext (Iso.inv_hom_id _) (Category.id_comp _)
  rw [hp, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

private theorem markedTetraLeg_end {I : SSet.{u+1}} {F : I ⟶ spaces.{u}} {v : (Δ[0] : SSet.{u+1}) ⟶ I}
    (p : Basepoint F v) (l : CoherentPointedReindexing.Lift p)
    (e : (Δ[1] : SSet.{u+1}) ⟶ simplicialUndercategory v) (i : Fin 2) :
    stdSimplex.δ (lastTwoFace i) ≫ (markedTetraLegChart ≫
      (simplicialUndercategoryHomEquiv p.edge Δ[1] (e ≫ l.map)).val) =
    strictTriangleChartInv ≫
      (simplicialUndercategoryHomEquiv p.edge Δ[0] ((stdSimplex.δ i ≫ e) ≫ l.map)).val := by
  have h := simplicialUndercategoryHomEquiv_naturality p.edge (stdSimplex.δ i) (e ≫ l.map)
  change ((simplicialUndercategoryHomEquiv p.edge Δ[0]) (stdSimplex.δ i ≫ e ≫ l.map)).val =
    Jn.map (𝟙 (Jn.obj (P.{u+1}, P.{u+1})) ×ₘ stdSimplex.δ i) ≫
      ((simplicialUndercategoryHomEquiv p.edge Δ[1]) (e ≫ l.map)).val at h
  rw [← Category.assoc, markedTetraLegChart_last, Category.assoc, Category.assoc, ← h,
    Category.assoc]
  rfl

private theorem coneLegChart_delta_one {S : SSet.{u}} (y : S _⦋0⦌) :
    stdSimplex.δ 1 ≫ coneLegChart y =
      SSet.const y ≫ simplicialRightConeDiagram.app S := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.{u}
  rw [← Iso.eq_comp_inv] at h
  change stdSimplex.δ 1 ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ Jn.map (SSet.const y ×ₘ 𝟙 P.{u}) = _
  rw [← Category.assoc, ← h, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]
  rfl

private theorem coneLegChart_delta_zero {S : SSet.{u}} (y : S _⦋0⦌) :
    stdSimplex.δ 0 ≫ coneLegChart y = simplicialRightConePoint.app S := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.{u}
  rw [← Iso.eq_comp_inv] at h
  change stdSimplex.δ 0 ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ Jn.map (SSet.const y ×ₘ 𝟙 P.{u}) = _
  rw [← Category.assoc, ← h, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  rfl

open HoyoisLocalizedComparison HypercoverIndex

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)

private abbrev originalMarkedLegTetrahedron (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v))
    (j : MarkedSource a) :=
  markedTetraLegChart ≫
    (simplicialUndercategoryHomEquiv (actualSourceCoconeBasepoint K a v).edge Δ[1]
      (originalMarkedConeLegMap a j ≫ l.map)).val

theorem originalMarkedLegTetrahedron_lower
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (j : MarkedSource a) :
    stdSimplex.δ (0 : Fin 4) ≫ originalMarkedLegTetrahedron K a v l j =
      SSet.yonedaEquiv.symm (originalSourceConeTriangle K j.obj.hom).simplex := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.{u+2}
  rw [← Iso.eq_comp_inv] at h
  change stdSimplex.δ (firstTwoFace 0) ≫ (markedTetraLegChart ≫ _) = _
  rw [← Category.assoc, markedTetraLegChart_first, ← h, Category.assoc]
  exact originalMarkedConeLeg_triangle K a v l j

theorem originalMarkedLegTetrahedron_upper
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (j : MarkedSource a) :
    stdSimplex.δ (1 : Fin 4) ≫ originalMarkedLegTetrahedron K a v l j =
      markedLegChart ≫ (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[1]
        (coneLegChart (strictMarkVertex a j) ≫ sourcePointedRightCone K a v l)).val := by
  let p := actualSourceCoconeBasepoint K a v
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.{u+2}
  rw [← Iso.eq_comp_inv] at h
  change stdSimplex.δ (firstTwoFace 1) ≫ (markedTetraLegChart ≫ _) = _
  rw [← Category.assoc, markedTetraLegChart_first, ← h, Category.assoc]
  have hs := pointedDiagram_readback p l (originalMarkedConeLegMap a j)
  exact congrArg (markedLegChart ≫ ·) hs.symm

private theorem originalMarkedConeLegMap_delta_one (j : MarkedSource a) :
    stdSimplex.δ 1 ≫ originalMarkedConeLegMap a j = SSet.const (originalMarkedConeBaseVertex a j) := by
  change stdSimplex.δ 1 ≫ (coneLegChart (strictMarkVertex a j) ≫ _) = _
  rw [← Category.assoc, coneLegChart_delta_one, Category.assoc, SSet.const_comp]
  rfl

private theorem originalMarkedConeLegMap_delta_zero (j : MarkedSource a) :
    stdSimplex.δ 0 ≫ originalMarkedConeLegMap a j = SSet.const (originalMarkedConeApexVertex a) := by
  change stdSimplex.δ 0 ≫ (coneLegChart (strictMarkVertex a j) ≫ _) = _
  rw [← Category.assoc, coneLegChart_delta_zero, markedRightCone_apex_eq_radial, originalMarkedConeApex_const]

private abbrev exactMarkedTriangleFamily (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) :=
  ∀ i : markedWithApex a,
    (simplicialUndercategoryHomEquiv (actualSourceCoconeBasepoint K a v).edge Δ[0]
      (SSet.const (markedWithApex_vertex a i) ≫ l.map)).val =
        strictJoinedTriangle (actualSourceStagePointMap K a v) (markedWithApex_map K a i)

/-- The two faces incident to the prefixed point and the original mark
or radial arrow are the prescribed strict triangles on the same lift. -/
theorem originalMarkedLegTetrahedron_strict_faces
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v))
    (hl : exactMarkedTriangleFamily K a v l) (j : MarkedSource a) :
    stdSimplex.δ (2 : Fin 4) ≫ originalMarkedLegTetrahedron K a v l j =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom (actualSourceStagePointMap K a v)
        (spacesHom (originalComponentLeg K a))).simplex ∧
    stdSimplex.δ (3 : Fin 4) ≫ originalMarkedLegTetrahedron K a v l j =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom (actualSourceStagePointMap K a v)
        (spacesHom (sourceStageRefinement K j.obj.hom))).simplex := by
  let p := actualSourceCoconeBasepoint K a v
  let e := originalMarkedConeLegMap a j
  have h₂ := markedTetraLeg_end p l e 0
  have h₃ := markedTetraLeg_end p l e 1
  have read (i : markedWithApex a) :
      strictTriangleChartInv ≫ (simplicialUndercategoryHomEquiv p.edge Δ[0]
        (SSet.const (markedWithApex_vertex a i) ≫ l.map)).val =
        SSet.yonedaEquiv.symm (spacesTriangleOfHom (actualSourceStagePointMap K a v)
          (markedWithApex_map K a i)).simplex := by
    let t : (Δ[2] : SSet.{u+2}) ⟶ spaces.{u+1} :=
      SSet.yonedaEquiv.symm (spacesTriangleOfHom (actualSourceStagePointMap K a v)
        (markedWithApex_map K a i)).simplex
    calc
      _ = strictTriangleChartInv.{u+2} ≫ (triangleChart.{u+2} ≫ t) :=
        congrArg (strictTriangleChartInv.{u+2} ≫ ·) (hl i)
      _ = (strictTriangleChartInv.{u+2} ≫ triangleChart.{u+2}) ≫ t := (Category.assoc _ _ _).symm
      _ = t := (congrArg (· ≫ t) strictTriangleChart_inv_hom.{u+2}).trans (Category.id_comp _)
  constructor
  · change stdSimplex.δ (lastTwoFace 0) ≫ (markedTetraLegChart ≫ _) = _
    refine h₂.trans ?_
    change strictTriangleChartInv ≫ (simplicialUndercategoryHomEquiv p.edge Δ[0]
      ((stdSimplex.δ 0 ≫ originalMarkedConeLegMap a j) ≫ l.map)).val = _
    rw [originalMarkedConeLegMap_delta_zero]
    exact read (.inr PUnit.unit)
  · change stdSimplex.δ (lastTwoFace 1) ≫ (markedTetraLegChart ≫ _) = _
    refine h₃.trans ?_
    change strictTriangleChartInv ≫ (simplicialUndercategoryHomEquiv p.edge Δ[0]
      ((stdSimplex.δ 1 ≫ originalMarkedConeLegMap a j) ≫ l.map)).val = _
    rw [originalMarkedConeLegMap_delta_one]
    exact read (.inl j)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
