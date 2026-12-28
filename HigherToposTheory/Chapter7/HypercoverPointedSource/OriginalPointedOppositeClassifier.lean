module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedEdgeTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedNativeFaces
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence

/-! The actual pointed slice opposite comparison reverses the entire
classified triangle of its given edge. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open RelativeNerve

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

private abbrev rightJoinEdgeIso := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0
private abbrev leftJoinEdgeIso := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1

private theorem oppositeJoinEdgeIso :
    rightJoinEdgeIso.{u}.inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋1⦌).inv ≫ SSet.opFunctor.map leftJoinEdgeIso.{u}.hom =
    (SSet.stdSimplex.opIso.{u} ⦋2⦌).inv := by
  let f := rightJoinEdgeIso.{u}.symm ≪≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
      (Iso.prod (Iso.refl (Δ[1] : SSet.{u})) (SSet.stdSimplex.opIso ⦋0⦌).symm) ≪≫
    (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋1⦌).symm ≪≫
    SSet.opFunctor.mapIso leftJoinEdgeIso.{u}
  let e := SSet.stdSimplex.opIso.{u} ⦋2⦌
  change f.hom = e.inv
  let k := SSet.stdSimplex.preimage ((f ≪≫ e).hom)
  have hk : SSet.stdSimplex.map k = (f ≪≫ e).hom := SSet.stdSimplex.map_preimage _
  let : IsIso (SSet.stdSimplex.map k) := hk.symm ▸ inferInstanceAs (IsIso (f ≪≫ e).hom)
  let : IsIso k := isIso_of_reflects_iso k SSet.stdSimplex
  apply (cancel_mono e.hom).1
  change (f ≪≫ e).hom = _
  rw [← hk, SimplexCategory.eq_id_of_isIso k, CategoryTheory.Functor.map_id, Iso.inv_hom_id]

private theorem oppositeJoinEdge_triangle {X : SSet.{u}} (t : LeanFormalizations.Quasicategories.simplicialJoin
    (Δ[0] : SSet.{u}) Δ[1] ⟶ X) :
    rightJoinEdgeIso.{u}.inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋1⦌).inv ≫ SSet.opFunctor.map t =
    (SSet.stdSimplex.opIso.{u} ⦋2⦌).inv ≫ SSet.opFunctor.map (leftJoinEdgeIso.{u}.inv ≫ t) := by
  let j := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv)
  let e := oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋1⦌
  calc
    _ = (rightJoinEdgeIso.{u}.inv ≫ j ≫ e.inv ≫ SSet.opFunctor.map leftJoinEdgeIso.{u}.hom) ≫
        SSet.opFunctor.map (leftJoinEdgeIso.{u}.inv ≫ t) := by
      simp only [j, e, Category.assoc, ← SSet.opFunctor.map_comp, Iso.hom_inv_id_assoc]
    _ = _ := congrArg (· ≫ SSet.opFunctor.map (leftJoinEdgeIso.{u}.inv ≫ t)) oppositeJoinEdgeIso

/-- The shared opposite slice reads the same entire joined triangle,
in reversed vertex order, on each actual pointed edge. -/
theorem originalPointedOppositeClassifier (x : pointedNerve.{u} _⦋1⦌) :
    rightJoinEdgeIso.{u+1}.inv ≫
      (((pointedSpacesSliceOppositeIso.{u}.hom ≫ (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).hom).app
        (op ⦋1⦌)) (SSet.opObjEquiv.symm x)).right =
      SSet.yonedaEquiv.symm (reversedKanTriangle KanCat.{u} (SSet.yonedaEquiv (pointedJoinedTriangle x))) := by
  let p := onePointSpaceVertex.{u}
  let t := simplicialUndercategoryIsoShared p
  let e := joinExtensionsOpIso p
  let k := RelativeNerve.oppositePointRestriction.{u}
  let r := leftJoinExtensionsRestrict k (SSet.opFunctor.map p)
  let c := RelativeNerve.pointOvercategoryAmbientIso.{u}
  let v := t.hom.app (op ⦋1⦌) x
  have hm : pointedSpacesSliceOppositeIso.{u}.hom ≫ (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).hom =
      SSet.opFunctor.map t.hom ≫ e.hom ≫ r ≫ c.hom := by
    unfold RelativeNerve.pointedSpacesSliceOppositeIso
    simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom]
    change (SSet.opFunctor.map t.hom ≫ e.hom ≫ r ≫ c.hom ≫ _) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hm]
  change rightJoinEdgeIso.{u+1}.inv ≫ (c.hom.app _ (r.app _ (e.hom.app _ (SSet.opObjEquiv.symm v)))).right = _
  have hr : r = leftJoinExtensionsRestrictTo k (show k ≫ SSet.opFunctor.map p = k ≫ SSet.opFunctor.map p from rfl) := by
    unfold leftJoinExtensionsRestrictTo
    rw [eqToHom_refl, Category.comp_id]
  rw [ambientRight_app, hr, leftJoinExtensionsRestrictTo_app_right, joinExtensionsOpIso_hom_app_right,
    Equiv.apply_symm_apply]
  have hv : v.right = (simplicialUndercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm x)).val := by
    rw [simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
    exact simplicialUndercategoryIsoShared_hom_app_right p _ _
  have hj := congrArg (· ≫ (simplicialNerveOppositeIso KanCat.{u}).hom) (oppositeJoinEdge_triangle v.right)
  have h₀ : rightJoinEdgeIso.{u+1}.inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u+1}) ×ₘ k) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u+1}) ⦋1⦌).inv ≫ SSet.opFunctor.map v.right ≫
      spacesNerveOppositeIso.{u}.hom =
      ((SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (leftJoinEdgeIso.{u+1}.inv ≫ v.right)) ≫
        (simplicialNerveOppositeIso KanCat.{u}).hom := by
    simpa only [Category.assoc] using hj
  refine h₀.trans ?_
  rw [hv]
  change ((SSet.stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (pointedJoinedTriangle x)) ≫
    (simplicialNerveOppositeIso KanCat.{u}).hom = _
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_map_op, Equiv.apply_symm_apply]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
