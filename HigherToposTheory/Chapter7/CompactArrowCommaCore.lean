module

public import HigherToposTheory.Chapter7.CompactArrowClassifier
public import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# The space of compact arrows with a fixed target test

The Cartesian restriction of the actual compact comma is a right fibration. Its strict
fiber at a parameter is the equivalence core of the original strict comma fiber. The right
fibration is also the restriction of the target test to the compact-domain classifier.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Keep the same compact comma and only its Cartesian edges over the parameter. -/
abbrev compactArrowCommaCore {Y : SSet.{u + 1}} [Y.Quasicategory] (F : Y _⦋0⦌) :
    SSet.{u + 1} :=
  (cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F)).toSSet

/-- The parameter projection on the Cartesian restriction of the actual compact comma. -/
abbrev compactArrowCommaCoreBase {Y : SSet.{u + 1}} [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowCommaCore F ⟶ Y :=
  (cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F)).ι ≫ compactArrowPointCommaBase Y F

theorem isRightFibration_compactArrowCommaCoreBase {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    IsRightFibration (compactArrowCommaCoreBase F) :=
  (isCartesianFibration_compactArrowPointCommaBase hY F).isRightFibration_cartesianEdgeSubcomplex

/-- The strict fiber of the Cartesian restriction is the maximal groupoid of the original strict
compact comma at this parameter. -/
def compactArrowCommaCoreFiberIso {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌) :
    pullback (compactArrowCommaCoreBase F) (SSet.const (X := Δ[0]) U) ≅
      (equivalenceCore (pullback (compactArrowPointCommaBase Y F)
        (SSet.const (X := Δ[0]) U)) : SSet.{u + 1}) :=
  cartesianEdgeFiberIsoCore (isCartesianFibration_compactArrowPointCommaBase hY F) (SSet.const U)

/-- The source of the compact-domain classifier family. -/
abbrev compactArrowClassifierSource {Y : SSet.{u + 1}} [Y.Quasicategory] :
    (arrowClassPullbackSubcategory (etaleLocallyConstantCompactArrows Y) : SSet.{u + 1}) ⟶ Y :=
  (arrowClassPullbackSubcategory _).ι ≫ (arrowClassFullSubcategory _).ι ≫ arrowEndpoint Y 0

private theorem compactArrowCommaCore_eq_preimage {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F) =
      (arrowClassPullbackSubcategory (etaleLocallyConstantCompactArrows Y)).preimage
        (compactArrowPointCommaArrow Y F) := by
  let L := etaleLocallyConstantCompactArrows Y
  let q := compactArrowPointCommaArrow Y F
  have hcart (e : (Δ[1] : SSet.{u + 1}) ⟶ compactArrowPointComma Y F) :
      IsCartesianEdge (compactArrowPointCommaBase Y F) e ↔
        IsCartesianEdge (arrowClassTarget L) (e ≫ q) :=
    isCartesianEdge_indexedArrowPointCommaBase_iff_arrowClassTarget
      (isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.1
        (EtaleSliceFibration.isCartesianFibration_targetEval hY)) F e
  ext d s
  change (∀ a : (Δ[1] : SSet.{u + 1}) ⟶ stdSimplex.obj d.unop,
    IsCartesianEdge (compactArrowPointCommaBase Y F) (a ≫ SSet.yonedaEquiv.symm s)) ↔
    ∀ a : (Δ[1] : SSet.{u + 1}) ⟶ stdSimplex.obj d.unop,
      IsCartesianEdge (arrowClassTarget L) (a ≫ SSet.yonedaEquiv.symm (q.app d s))
  rw [← SSet.yonedaEquiv_symm_comp]
  simp only [hcart, Category.assoc]

/-- The same total Cartesian comma is the strict pullback of the represented target test
along the source of the compact-domain classifier. The isomorphism preserves the map to
the original comma and thus all base restrictions. -/
theorem exists_compactArrowCommaCoreClassifierPullbackIso {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    ∃ i : compactArrowCommaCore F ≅ pullback compactArrowClassifierSource (sliceProj F),
      i.hom ≫ pullback.fst _ _ ≫ arrowClassPullbackTarget (etaleLocallyConstantCompactArrows Y) =
        compactArrowCommaCoreBase F := by
  let L := etaleLocallyConstantCompactArrows Y
  let A := arrowClassPullbackSubcategory L
  let q := compactArrowPointCommaArrow Y F
  let b := compactArrowPointCommaSlice Y F
  let C := cartesianEdgeSubcomplex (compactArrowPointCommaBase Y F)
  let e := eqToIso (congrArg SSet.Subcomplex.toSSet (compactArrowCommaCore_eq_preimage hY F))
  let pr : (A.preimage q).toSSet ⟶ A.toSSet := A.fromPreimage q
  have hpr : pr ≫ A.ι = (A.preimage q).ι ≫ q := A.fromPreimage_ι q
  have hpb : IsPullback pr ((A.preimage q).ι ≫ b) compactArrowClassifierSource (sliceProj F) := by
    have h₁ : IsPullback (A.preimage q).ι pr q A.ι := (A.isPullback_fromPreimage q).flip
    have h₂ : IsPullback q b ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) (sliceProj F) :=
      IsPullback.of_hasPullback _ _
    exact (h₁.paste_horiz h₂.flip).flip
  refine ⟨e ≪≫ hpb.isoPullback, ?_⟩
  have inclEq {D E : (compactArrowPointComma Y F).Subcomplex} (h : D = E) :
      (eqToIso (congrArg SSet.Subcomplex.toSSet h)).hom ≫ E.ι = D.ι := by
    subst E
    simp
  have he : e.hom ≫ (A.preimage q).ι = C.ι :=
    inclEq (compactArrowCommaCore_eq_preimage hY F)
  calc
    _ = e.hom ≫ pr ≫ A.ι ≫ arrowClassTarget L := by
      change (e.hom ≫ hpb.isoPullback.hom) ≫ pullback.fst _ _ ≫ A.ι ≫ arrowClassTarget L = _
      rw [Category.assoc, IsPullback.isoPullback_hom_fst_assoc]
    _ = (e.hom ≫ (A.preimage q).ι) ≫ q ≫ arrowClassTarget L := by
      calc
        _ = e.hom ≫ (pr ≫ A.ι) ≫ arrowClassTarget L :=
          congrArg (e.hom ≫ ·) (Category.assoc pr A.ι _).symm
        _ = _ := by rw [hpr]; simp only [Category.assoc]
    _ = _ := congrArg (· ≫ q ≫ arrowClassTarget L) he

end

end HigherToposTheory
