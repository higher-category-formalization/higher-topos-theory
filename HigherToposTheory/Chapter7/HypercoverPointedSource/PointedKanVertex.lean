module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictHomStage
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares

/-! The strict comparison sends a literal point to its original Kan
edge, read in the actual pointed-spaces undercategory. -/

open CategoryTheory Opposite MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve RelativeNerve

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

private abbrev ambientPointed :=
  ambientOvercategoryIso kanOppNerveIso.{u} nativePoint.{u} rightSpacesPoint.{u} nativePoint_unlift

private def strictPointRightMap {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    (Δ[0] : SSet.{u+1}) ⟶ simplicialOvercategory rightSpacesPoint.{u} :=
  SSet.const (strictVertex kPoint (strictKanPoint f)) ≫ strictComparison kPoint ≫
    ambientPointed.{u}.hom ≫ (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).inv

private theorem strictKanPoint_edge_unlift {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    (coherentNerveEdgeOfPoint (strictSlicePoint kPoint (strictKanPoint f))).val ≫
        kanOppNerveIso.{u}.hom = ordinaryIntervalEdge f.op := by
  rw [strictKanPoint_slicePoint]
  exact ordinaryIntervalEdge_lift f.op

private theorem strictPointRightMap_edge {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    overPointEdge rightSpacesPoint (strictPointRightMap f) = ordinaryIntervalEdge f.op := by
  let z := strictVertex kPoint (strictKanPoint f)
  let t := (strictComparison kPoint).app (op ⦋0⦌) z
  let e := ambientPointed.{u}
  let j := (simplicialJoinStdIso.{u+1} 0 0).inv
  have ht := comparison_vertex_joinedEdge kPoint (strictKanPoint f)
  have hs : j ≫ t.right = (coherentNerveEdgeOfPoint (strictSlicePoint kPoint (strictKanPoint f))).val := by
    change j ≫ joinedEdge nativePoint (comparedVertex kPoint (strictKanPoint f)) = _
    rw [ht, Iso.inv_hom_id_assoc]
  rw [overPointEdge, overPoint_join]
  have h : strictPointRightMap f ≫ (simplicialOvercategoryIsoShared rightSpacesPoint).hom =
      SSet.const (X := Δ[0]) ((e.hom.app (op ⦋0⦌)) t) := by
    let E := simplicialOvercategoryIsoShared rightSpacesPoint.{u}
    change (SSet.const z ≫ strictComparison kPoint ≫ e.hom ≫ E.inv) ≫ E.hom = _
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← SSet.const_comp, ← SSet.const_comp]
    rfl
  rw [h, SSet.yonedaEquiv_const]
  change j ≫ (e.hom.app (op ⦋0⦌) t).right = _
  rw [ambientRight_app, ← Category.assoc, hs]
  exact strictKanPoint_edge_unlift f

private abbrev kanPointVertex {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    (simplicialUndercategory onePointSpaceVertex.{u}) _⦋0⦌ :=
  underVertexOfEdge (spacesEdgeOfHom f)

private theorem classifiedUnderEdge_kanPoint {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    classifiedUnderEdge onePointSpaceVertex (SSet.const (kanPointVertex f)) = ordinaryIntervalEdge f := by
  let e := spacesEdgeOfHom f
  change (simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryHomEquiv _ Δ[0] (SSet.const (underVertexOfEdge e))).val = _
  rw [← SSet.yonedaEquiv_symm_zero (underVertexOfEdge e)]
  dsimp only [underVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  rfl

private theorem overPointEdge_injective {T : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ T) :
    Function.Injective (overPointEdge p) := by
  intro f g h
  apply (simplicialOvercategoryHomEquiv p Δ[0]).injective
  apply Subtype.ext
  exact (cancel_epi (simplicialJoinStdIso 0 0).inv).1 h

/-- The exact strict comparison vertex is the pointing edge in the
original pointed-spaces undercategory. -/
theorem originalPointedKanComparison_vertex {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    SSet.const (X := Δ[0]) (strictVertex kPoint (strictKanPoint f)) ≫ pointedKanComparison =
      reversePoint (SSet.const (kanPointVertex f)) := by
  let E := pointedSpacesSliceOppositeIso.{u}
  have h := pointedSpacesSliceOpposite_edge (SSet.const (kanPointVertex f))
  rw [classifiedUnderEdge_kanPoint, ordinaryIntervalEdge_op] at h
  have h' := overPointEdge_injective _ ((strictPointRightMap_edge f).trans h.symm)
  have result := congrArg (· ≫ E.inv) h'
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at result
  exact result

end
end HigherToposTheory.HoyoisEquivalenceRecognition
