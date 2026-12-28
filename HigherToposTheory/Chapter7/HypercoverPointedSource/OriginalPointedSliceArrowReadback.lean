module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedSliceTriangleChart

/-! The source arrow of the native slice equality reads as the exact
actual pointed arrow through the original comparison chart. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open RelativeNerve RelativeHomotopyBoundary

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private abbrev originalNativeAmbientIso :=
  ambientOvercategoryIso kanOppNerveIso.{u} nativePoint.{u} rightSpacesPoint.{u} nativePoint_unlift

private theorem raisedOppositeTriangle_unlift (T : spaces.{u} _⦋2⦌) :
    raisedOppositeTriangle T ≫ kanOppNerveIso.{u}.hom =
      SSet.yonedaEquiv.symm (reversedKanTriangle KanCat.{u} T) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (Iso.inv_hom_id_app kanOppNerveIso.{u} (op ⦋2⦌)) _

/-- The exact original face of the lifted tetrahedron reads as the
original pointed edge after the actual opposite chart. -/
theorem originalPointedSliceArrowReadback {w j : Ord KOp.{u}}
    {g : w ⟶ j} {m : j ⟶ originalOppositeKanObj onePointSpace.{u}}
    {p : w ⟶ originalOppositeKanObj onePointSpace.{u}}
    (x : pointedNerve.{u} _⦋1⦌)
    (T : Edge.CompStruct (simplicialNerveEdge g) (simplicialNerveEdge m) (simplicialNerveEdge p))
    (hT : SSet.yonedaEquiv.symm T.simplex = raisedOppositeTriangle
      (SSet.yonedaEquiv (pointedJoinedTriangle x))) :
    ((toNativeShared.{u} ≫ pointedKanSliceIso.{u}.hom).app (op ⦋1⦌) (triangleEdgeInSlice T).edge) =
      SSet.opObjEquiv.symm x := by
  let e := originalNativeAmbientIso.{u}
  let E := pointedKanSliceIso.{u}
  let L := pointedSpacesSliceOppositeIso.{u}.hom ≫ (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).hom
  let z := SSet.opObjEquiv.symm x
  have hcancel : E.hom ≫ L = e.hom := by
    change (e.hom ≫ (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).inv ≫
      pointedSpacesSliceOppositeIso.{u}.inv) ≫
      (pointedSpacesSliceOppositeIso.{u}.hom ≫ (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).hom) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have h : (e.hom.app (op ⦋1⦌) (toNativeShared.{u}.app (op ⦋1⦌) (triangleEdgeInSlice T).edge)) =
      L.app (op ⦋1⦌) z := by
    apply Under.UnderMorphism.ext
    apply (cancel_epi rightJoinEdgeIso.{u+1}.inv).1
    rw [ambientRight_app, ← Category.assoc, originalNativeSliceTriangleChart, hT,
      raisedOppositeTriangle_unlift]
    exact (originalPointedOppositeClassifier x).symm
  have H : L.app (op ⦋1⦌) ((E.hom.app (op ⦋1⦌))
      (toNativeShared.{u}.app (op ⦋1⦌) (triangleEdgeInSlice T).edge)) =
      L.app (op ⦋1⦌) z :=
    (ConcreteCategory.congr_hom (congrArg (fun k => k.app (op ⦋1⦌)) hcancel) _).trans h
  let : IsIso L := inferInstanceAs (IsIso (pointedSpacesSliceOppositeIso.{u}.hom ≫
    (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).hom))
  exact (mono_iff_injective (L.app (op ⦋1⦌))).1 inferInstance H

end
end HigherToposTheory.HoyoisEquivalenceRecognition
