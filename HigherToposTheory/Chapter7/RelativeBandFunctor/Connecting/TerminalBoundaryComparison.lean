module

import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.OriginalHemisphere.TargetEvaluationCoherentInverse
import all HigherToposTheory.Chapter6.OriginalHemisphere.HemisphereClassifierComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter6.PointedCotensorMaps
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopySliceProduct
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter6.RelativeHomotopyActionNative

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

open RelativeHomotopyDeltaComparison
section
variable {S : SSet.{u}} [S.Quasicategory] {u v : S _⦋0⦌}
    {Y : Over S} [Y.left.Quasicategory] {y : Y.left _⦋0⦌}

def terminalTarget (k : Y ⟶ pointRepresentable v)
    (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) y)))
    (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v)))) :
    HomotopyCategory.mk (Y.hom.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk v :=
  eqToIso (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app k.w (op ⦋0⦌)) y).symm) ≪≫
    (mapHomotopyCategory (pointRepresentable v).hom).mapIso (tk.uniqueUpToIso tv) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (pointProjection_vertex (Edge.id v)))

open RelativeHomotopyActionReconciliation
omit [S.Quasicategory] [Y.left.Quasicategory] in
theorem terminalSection {A R : Over S}
    (r : A ⟶ R) (s : A ⟶ pointRepresentable v)
    (j : R ⟶ Y) (k : Y ⟶ pointRepresentable v)
    (l : R ⟶ A) (hl : l ≫ r = 𝟙 R) (hk : j ≫ k = l ≫ s)
    (x : A.left _⦋0⦌) (a : R.left _⦋0⦌)
    (hr : r.left.app (op ⦋0⦌) x = a)
    (hs : s.left.app (op ⦋0⦌) x = overcategoryVertex (Edge.id v))
    (tx : IsTerminal (HomotopyCategory.mk x))
    (ta : IsTerminal (HomotopyCategory.mk a))
    (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v))))
    (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) (j.left.app (op ⦋0⦌) a)))) :
    ∃ hv : Y.hom.app (op ⦋0⦌) (j.left.app (op ⦋0⦌) a) = v,
      terminalTarget k tk tv = eqToIso (congrArg HomotopyCategory.mk hv) := by
  let z := l.left.app (op ⦋0⦌) a
  have hz : a = r.left.app (op ⦋0⦌) z :=
    by
      have hl' : l.left ≫ r.left = 𝟙 R.left := congrArg Over.Hom.left hl
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl' (op ⦋0⦌)) a).symm
  have hm : s.left.app (op ⦋0⦌) z = k.left.app (op ⦋0⦌) (j.left.app (op ⦋0⦌) a) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Over.Hom.left hk) (op ⦋0⦌)) a).symm
  have hq := ConcreteCategory.congr_hom (NatTrans.congr_app j.w (op ⦋0⦌)) a
  have hv : R.hom.app (op ⦋0⦌) a = v :=
    (congrArg (R.hom.app (op ⦋0⦌)) hr.symm).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (r.w.trans s.w.symm) (op ⦋0⦌)) x).trans
        ((congrArg ((pointRepresentable v).hom.app (op ⦋0⦌)) hs).trans (pointProjection_vertex _)))
  obtain ⟨_,hh⟩ := rawTerminalSquare (r.w.trans s.w.symm) hz hr hm hs hq hv
    (pointProjection_vertex (Edge.id v)) rfl ta tv (tx.from (HomotopyCategory.mk z))
  refine ⟨hq.trans hv,?_⟩
  apply Iso.ext
  have ht : ta.from (HomotopyCategory.mk a) = 𝟙 _ := ta.hom_ext _ _
  have hc : tv.from (HomotopyCategory.mk (k.left.app (op ⦋0⦌) (j.left.app (op ⦋0⦌) a))) =
      (tk.uniqueUpToIso tv).hom := tv.hom_ext _ _
  rw [ht,hc] at hh
  simp only [homMapEq,eqToHom_refl,Category.comp_id] at hh
  erw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans] at hh
  exact hh.symm

omit [S.Quasicategory] [Y.left.Quasicategory] in
theorem terminalMove {x : Y.left _⦋0⦌} (k : Y ⟶ pointRepresentable v)
    (tx : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) x)))
    (ty : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) y)))
    (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v))))
    (m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory Y.hom).map m ≫ (terminalTarget k ty tv).hom =
      (terminalTarget k tx tv).hom := by
  let hx := ConcreteCategory.congr_hom (NatTrans.congr_app k.w (op ⦋0⦌)) x
  let hy := ConcreteCategory.congr_hom (NatTrans.congr_app k.w (op ⦋0⦌)) y
  have h : homMapEq (pointRepresentable v).hom hx.symm hy (homMapEq k.left rfl rfl m) =
      (mapHomotopyCategory Y.hom).map m := by
    rw [homMapEq_comp, homMapEq_congr k.w _ _ rfl rfl]
    unfold homMapEq
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  rw [← h]
  change _ ≫ homMapEq (pointRepresentable v).hom hy.symm (pointProjection_vertex (Edge.id v))
    (ty.uniqueUpToIso tv).hom =
    homMapEq (pointRepresentable v).hom hx.symm (pointProjection_vertex (Edge.id v))
      (tx.uniqueUpToIso tv).hom
  rw [homMapEq_comp_hom]
  exact congrArg (homMapEq _ _ _) (tv.hom_ext _ _)
end
open RelativeHomotopyActionReconciliation
theorem joinedTerminal {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌} (e : Edge a b) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) n)
    (k : targetOver e n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hk : nativeTargetIncl e n ≫ k = evaluatedSphereToRepresentable e n υ)
    (he : categoricalEquivalences k.left) :
    let z := coneSliceVertex υ.cone υ.cone_restrict
    let y := (nativeTargetIncl e n).left.app (op ⦋0⦌) z
    ∃ (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) y)))
      (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex υ.evaluation)))))
      (hv : (targetOver e n).hom.app (op ⦋0⦌) y = overcategoryVertex υ.evaluation),
      terminalTarget k tk tv = eqToIso (congrArg HomotopyCategory.mk hv) := by
  intro z y
  let R := nativeTargetCones e n
  let A := Over.mk (sphereConeRestriction υ ≫ R.hom)
  let r : A ⟶ R := Over.homMk (sphereConeRestriction υ) rfl
  let s : A ⟶ pointRepresentable (overcategoryVertex υ.evaluation) :=
    Over.homMk (sphereConeToRepresentable υ) (sphereConeToRepresentable_projection υ)
  let L := overSection r (sphereConeRestriction_trivialKanFibrations υ)
  let x := foldedConeVertex υ.cone
  have hr : r.left.app (op ⦋0⦌) x = z := foldedConeVertex_restrict υ.cone_restrict
  have hs : s.left.app (op ⦋0⦌) x = overcategoryVertex (Edge.id (overcategoryVertex υ.evaluation)) :=
    foldedConeVertex_edge υ.evaluation (SSet.const (boundaryLastVertex n)) υ.evaluation_eq.symm
  let : (targetOver e n).left.Quasicategory := targetOver_quasicategory e n
  let : R.left.Quasicategory := quasicategory_simplicialOvercategory _
  let : A.left.Quasicategory := quasicategory_simplicialOvercategory _
  let : (pointRepresentable (overcategoryVertex υ.evaluation)).left.Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hz : IsFinal R.left z := isFinal_coneSliceVertex υ.isLimit υ.cone_restrict
  have hj : categoricalEquivalences (nativeTargetIncl e n).left :=
    nativeTargetComparison_categoricalEquivalences e n
  let tk := (isTerminal_of_categoricalEquivalence
    (categoricalEquivalences.comp_mem _ _ hj he) hz).some
  let tv := (isTerminal_overcategoryVertex_id (overcategoryVertex υ.evaluation)).some
  let tx := rawTerminalLift (sphereConeToRepresentable_trivialKanFibrations υ) hs
    (overcategoryVertex_id_final _)
  let ta := ((SimplicialMap.isHFinal_iff_isFinal _).2 hz).isTerminal_homotopyCategory.some
  exact ⟨tk,tv,terminalSection r s (nativeTargetIncl e n) k L.val L.property hk x z hr hs tx ta tv tk⟩

theorem moveFromJoined {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌} (e : Edge a b) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) n)
    (k : targetOver e n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hk : nativeTargetIncl e n ≫ k = evaluatedSphereToRepresentable e n υ)
    (he : categoricalEquivalences k.left)
    (B : ArrowConeBundle e) :
    let z := (nativeTargetIncl e n).left.app (op ⦋0⦌) (coneSliceVertex υ.cone υ.cone_restrict)
    let y := (hemiTgtOverIso e n).hom.app (op ⦋0⦌)
      (coneSliceVertex (B.hemiTgt n).cone (B.hemiTgt n).base_eq)
    ∃ (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) y)))
      (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex υ.evaluation)))))
      (hv : (targetOver e n).hom.app (op ⦋0⦌) z = overcategoryVertex υ.evaluation),
      ∀ m : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y,
        (mapHomotopyCategory (targetOver e n).hom).map m ≫ (terminalTarget k tk tv).hom =
          eqToHom (congrArg HomotopyCategory.mk hv) := by
  intro z y
  obtain ⟨tz,tv,hv,ht⟩ := joinedTerminal e n υ k hk he
  let : (hemisphereTarget e n).Quasicategory := targetOver_quasicategory e n
  let : (targetOver e n).left.Quasicategory := targetOver_quasicategory e n
  let : (pointRepresentable (overcategoryVertex υ.evaluation)).left.Quasicategory :=
    quasicategory_simplicialOvercategory _
  have fy : IsFinal (targetOver e n).left y := RelativeHomotopyDeltaComparison.isFinal_map_iso
    (hemiTgtOverIso e n) (isFinal_coneSliceVertex' (B.hemiTgt n).base_eq (B.hemiTgt n).isLimit)
  let ty := (isTerminal_of_categoricalEquivalence he fy).some
  refine ⟨ty,tv,hv,?_⟩
  intro m
  exact (terminalMove k tz ty tv m).trans (congrArg Iso.hom ht)
theorem projectedTerminal {A S D : SSet.{u}} (Y : A ⟶ S) (p : S ⟶ D)
    {z w : A _⦋0⦌} {v : S _⦋0⦌} {a b : D _⦋0⦌}
    (m : HomotopyCategory.mk z ⟶ HomotopyCategory.mk w)
    (t : HomotopyCategory.mk (Y.app (op ⦋0⦌) w) ⟶ HomotopyCategory.mk v)
    (hz : p.app (op ⦋0⦌) (Y.app (op ⦋0⦌) z) = a)
    (hw : p.app (op ⦋0⦌) (Y.app (op ⦋0⦌) w) = b)
    (hv : Y.app (op ⦋0⦌) z = v)
    (ht : (mapHomotopyCategory Y).map m ≫ t = eqToHom (congrArg HomotopyCategory.mk hv)) :
    homMapEq p hz.symm hw (homMapEq Y rfl rfl m) ≫ homMapEq p hw.symm rfl t =
    eqToHom (congrArg HomotopyCategory.mk (hz.symm.trans (congrArg (p.app (op ⦋0⦌)) hv))) := by
  rw [homMapEq_comp_hom]
  have hm : homMapEq Y rfl rfl m = (mapHomotopyCategory Y).map m := by
    unfold homMapEq
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  erw [hm,ht]
  subst a v
  exact homMapEq_id p rfl
namespace RelativeHomotopySequence
variable {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) (n : ℕ)

theorem collapseShape :
    hemiTgtToFibArrow.{u} n ≫ (fibArrowIsoFatJoin (Equator n)).hom =
      collapseUpper (equatorUpper n) := by
  unfold hemiTgtToFibArrow collapseUpper
  apply pushout.hom_ext
  · rw [arrowShapeInl_map_assoc,arrowShapeInl_fibArrowIsoFatJoin,pushout.inl_desc,
      id_whiskerRight,Category.id_comp]
    rfl
  · rw [arrowShapeInr_map_assoc,arrowShapeInr_fibArrowIsoFatJoin,pushout.inr_desc]
theorem collapseProj :
    hemiTgtToFibArrow.{u} n ≫ arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator n)) =
    arrowShapeProj (equatorUpper n) := by
  unfold hemiTgtToFibArrow
  exact arrowShapeMap_proj _ _ _

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
theorem upperComparison :
    hemisphereTargetComparison f n =
      simplicialOvercategoryRestrict (fibArrowToJoin n) (edgeDiagram_precomp f _ (fibArrowToJoin_proj n)) ≫
      simplicialOvercategoryRestrict (hemiTgtToFibArrow n) (edgeDiagram_precomp f _ (collapseProj n)) ≫
      (hemiTgtOverIso f n).hom := by
  have hc : hemiTgtToFibArrow.{u} n ≫ fibArrowToJoin n =
      collapseUpper (equatorUpper n) ≫ fatJoinComparison (Equator n) (Δ[0] : SSet.{u}) := by
    rw [fibArrowToJoin,← Category.assoc,collapseShape]
  apply pullback.hom_ext
  · erw [hemisphereTargetComparison,Category.assoc,Category.assoc,Category.assoc,Category.assoc,upperCylinderOverPullback,
      (upperCylinderOver_isPullback f n).isoPullback_hom_fst,hemiTgtOverIso,arrowShapeOverIso,
      (arrowShapeOver_isPullback f (equatorUpper n)).isoPullback_hom_fst]
    erw [simplicialOvercategoryRestrict_comp_eq,simplicialOvercategoryRestrict_comp_eq,
      simplicialOvercategoryRestrict_comp_eq,simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr (by erw [Category.assoc,Category.assoc,hc]) _ _
  · erw [hemisphereTargetComparison,Category.assoc,Category.assoc,Category.assoc,Category.assoc,upperCylinderOverPullback,
      (upperCylinderOver_isPullback f n).isoPullback_hom_snd,hemiTgtOverIso,arrowShapeOverIso,
      (arrowShapeOver_isPullback f (equatorUpper n)).isoPullback_hom_snd]
    erw [simplicialOvercategoryRestrict_comp_eq,simplicialOvercategoryRestrict_comp_eq,
      simplicialOvercategoryRestrict_comp_eq,simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr (by erw [Category.assoc,Category.assoc,hc]) _ _
def joinProj (K : SSet.{u}) :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialJoinStdIso 0 0).hom
theorem joinDiagram (R : SSet.{u}) : overcategoryJoinDiagram (SSet.const y)
    (SSet.const (overcategoryVertex f) : R ⟶ _) = edgeDiagram f (joinProj R) := by
  have hC : (SSet.const (overcategoryVertex f) : R ⟶ _) =
      stdSimplex.isTerminalObj₀.from R ≫ SSet.yonedaEquiv.symm (overcategoryVertex f) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hC, overcategoryJoinDiagram_comp]
  have hV : overcategoryJoinDiagram (SSet.const y) (SSet.yonedaEquiv.symm (overcategoryVertex f)) =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [overcategoryJoinDiagram, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
  rw [hV, ← Category.assoc]
  rfl

abbrev sliceCones (R : SSet.{u}) := simplicialOvercategory (SSet.const (overcategoryVertex f) : R ⟶ _)
def Φ (R : SSet.{u}) : sliceCones f R ≅ simplicialOvercategory (edgeDiagram f (joinProj R)) :=
  iteratedOvercategoryJoinIso (SSet.const y) (SSet.const (overcategoryVertex f) : R ⟶ _) ≪≫
    eqToIso (congrArg simplicialOvercategory (joinDiagram f R))

set_option maxHeartbeats 500000 in
theorem joinedIso (R : SSet.{u}) : (rightConeSliceIso f R).hom = (Φ f R).hom := by
  have h : (diagramSliceReassociation (pointClass y)
      (SSet.const (overcategoryVertex f) : R ⟶ _)).hom =
      (iteratedOvercategoryJoinIso (pointClass y) (SSet.const (overcategoryVertex f) : R ⟶ _)).hom := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    have h₁ := diagramSliceReassociation_probe (pointClass y)
      (SSet.const (overcategoryVertex f) : R ⟶ _) (𝟙 _)
    have h₂ := overcategoryJoinDiagram_iteratedOvercategoryJoinIso (pointClass y)
      (SSet.const (overcategoryVertex f) : R ⟶ _) (𝟙 _)
    erw [Category.id_comp] at h₁ h₂
    exact h₁.trans h₂.symm
  unfold rightConeSliceIso Φ
  simp only [Iso.trans_hom]
  erw [h]
  rfl
variable {R : SSet.{u}}
theorem probe {T : SSet.{u}} (g : T ⟶ sliceCones f R) :
    (simplicialOvercategoryHomEquiv _ T (g ≫ (Φ f R).hom)).val =
      (simplicialJoinAssociator T R Δ[0]).inv ≫
        overcategoryJoinDiagram (SSet.const y) (overcategoryJoinDiagram _ g) := by
  have hEqVal : ∀ {p₁ p₂ : simplicialJoin R (Δ[0] : SSet.{u}) ⟶ C} (hp : p₁ = p₂)
      (w : T ⟶ simplicialOvercategory p₁),
      (simplicialOvercategoryHomEquiv p₂ T (w ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
        (simplicialOvercategoryHomEquiv p₁ T w).val := by
    rintro p₁ _ rfl w; simp
  dsimp only [Φ,Iso.trans_hom]
  rw [← Category.assoc,hEqVal (joinDiagram f R)]
  exact overcategoryJoinDiagram_iteratedOvercategoryJoinIso _ _ g

abbrev sl (y : C _⦋0⦌) := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
variable {s : simplicialJoin (Δ[0] : SSet.{u}) R ⟶ sl y}
theorem conePoint (J : EdgeLimitCone f (joinProj R))
    (hs : simplicialJoinInr _ _ ≫ s = SSet.const (overcategoryVertex f))
    (hJ : overcategoryAmbientCone (SSet.const y) s = J.cone) :
    (Φ f R).hom.app (op ⦋0⦌) (coneSliceVertex s hs) = coneSliceVertex J.cone J.base_eq := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,probe]
  have hc : overcategoryJoinDiagram _ (SSet.yonedaEquiv.symm (coneSliceVertex s hs)) = s := by
    rw [overcategoryJoinDiagram,← simplicialOvercategoryVertexEquiv_apply_val,coneSliceVertex,
      Equiv.apply_symm_apply]
  rw [hc,coneSliceVertex,Equiv.apply_symm_apply]
  exact hJ

theorem targetOnCone (υ : SphereTruncation (overcategoryVertex f) n)
    (J : EdgeLimitCone f (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const y) υ.cone = J.cone) :
    (nativeTargetIncl f n).left.app (op ⦋0⦌) (coneSliceVertex υ.cone υ.cone_restrict) =
      (hemiTgtOverIso f n).hom.app (op ⦋0⦌)
        ((simplicialOvercategoryRestrict (hemiTgtToFibArrow n) (edgeDiagram_precomp f _ (collapseProj n))).app
          (op ⦋0⦌) ((simplicialOvercategoryRestrict (fibArrowToJoin n)
            (edgeDiagram_precomp f _ (fibArrowToJoin_proj n))).app (op ⦋0⦌)
            (coneSliceVertex J.cone J.base_eq))) := by
  change (nativeTargetComparison f n).app _ _ = _
  erw [nativeTargetComparison,joinedIso,upperComparison,NatTrans.comp_app,types_comp_apply,
    conePoint f J υ.cone_restrict hJ]
  rfl

abbrev pathToJoin (n : ℕ) := hemiTgtToFibArrow.{u} n ≫ fibArrowToJoin n
theorem pathProj (n : ℕ) : pathToJoin.{u} n ≫ fibJoinProj n = arrowShapeProj (equatorUpper n) := by
  rw [pathToJoin,Category.assoc,fibArrowToJoin_proj,collapseProj]
theorem pathBase (n : ℕ) :
    (pathToJoin.{u} n).app (op ⦋0⦌) (hemiTgtBase n) = fibJoinBase n := by
  rw [pathToJoin,NatTrans.comp_app,types_comp_apply,hemiTgtToFibArrow_base,fibArrowToJoin_base]

theorem pathVertex (υ : SphereTruncation (overcategoryVertex f) n)
    (J : EdgeLimitCone f (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const y) υ.cone = J.cone) :
    (nativeTargetIncl f n).left.app (op ⦋0⦌) (coneSliceVertex υ.cone υ.cone_restrict) =
      (hemiTgtOverIso f n).hom.app (op ⦋0⦌)
        ((simplicialOvercategoryRestrict (pathToJoin n) (edgeDiagram_precomp f _ (pathProj n))).app
          (op ⦋0⦌) (coneSliceVertex J.cone J.base_eq)) := by
  rw [targetOnCone f n υ J hJ]
  have h := simplicialOvercategoryRestrict_comp_eq (hemiTgtToFibArrow n) (fibArrowToJoin n)
    (edgeDiagram_precomp f _ (fibArrowToJoin_proj n)) (edgeDiagram_precomp f _ (collapseProj n))
  exact congrArg ((hemiTgtOverIso f n).hom.app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (coneSliceVertex J.cone J.base_eq))

variable [C.Quasicategory]
set_option backward.isDefEq.respectTransparency false in
theorem pathMap (υ : SphereTruncation (overcategoryVertex f) n)
    (J : EdgeLimitCone f (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const y) υ.cone = J.cone) (B : ArrowConeBundle f) :
    let proj := boundarySliceToSource f
    let Y := targetOver f n
    let z := (nativeTargetIncl f n).left.app (op ⦋0⦌) (coneSliceVertex υ.cone υ.cone_restrict)
    let w := (hemiTgtOverIso f n).hom.app (op ⦋0⦌) (coneSliceVertex (B.hemiTgt n).cone (B.hemiTgt n).base_eq)
    ∃ (m : HomotopyCategory.mk z ⟶ HomotopyCategory.mk w)
      (hz : proj.app (op ⦋0⦌) (Y.hom.app (op ⦋0⦌) z) = J.eval (fibJoinBase n) (fibJoinProj_base n))
      (hw : proj.app (op ⦋0⦌) (Y.hom.app (op ⦋0⦌) w) = B.hemiTgtVertex n),
      homMapEq proj hz.symm hw (homMapEq Y.hom rfl rfl m) =
        J.res (B.hemiTgt n) (pathToJoin n) (pathProj n) (fibJoinBase n) (fibJoinProj_base n)
          (hemiTgtBase n) (hemiTgtBase_proj n) (pathBase n) := by
  intro proj Y z w
  let E := hemiTgtOverIso f n
  have H : E.hom ≫ Y.hom ≫ proj = simplicialOvercategoryRestrict (SSet.const (hemiTgtBase n))
      (const_edgeDiagram_eq f (hemiTgtBase n) (hemiTgtBase_proj n)) := by
    have hp : Y.hom ≫ proj =
        hemisphereTargetEvaluation f n ≫ RelativeHomotopyBoundary.edgeSourceSlice f := by
      change (hemisphereTargetEvaluation f n ≫ (nativeBaseIso f).inv) ≫
        ((nativeBaseIso f).hom ≫ RelativeHomotopyBoundary.edgeSourceSlice f) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso f).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hp]
    exact hemiTgtOverIso_comp_targetEval f n
  let R := simplicialOvercategoryRestrict (pathToJoin n) (edgeDiagram_precomp f _ (pathProj n))
  let t := (isTerminal_coneSliceVertex (B.hemiTgt n).base_eq (B.hemiTgt n).isLimit).some
  let q := R.app (op ⦋0⦌) (coneSliceVertex J.cone J.base_eq)
  let m := t.from (HomotopyCategory.mk q)
  have hq : z = E.hom.app (op ⦋0⦌) q := pathVertex f n υ J hJ
  have hBase := (edgeConeEval_restrict f (pathToJoin n) (pathProj n) J.cone J.base_eq
    (hemiTgtBase n) (hemiTgtBase_proj n) (fibJoinBase n) (fibJoinProj_base n) (pathBase n)).symm
  refine ⟨homMapEq E.hom hq rfl m, ?_, ?_, ?_⟩
  · rw [hq]
    change (E.hom ≫ Y.hom ≫ proj).app (op ⦋0⦌) q = _
    rw [H]; exact hBase.symm
  · change (E.hom ≫ Y.hom ≫ proj).app (op ⦋0⦌) (coneSliceVertex (B.hemiTgt n).cone (B.hemiTgt n).base_eq) = _
    rw [H]; rfl
  · rw [homMapEq_comp,homMapEq_comp,homMapEq_congr H _ _ hBase rfl]
    exact homMapEq_eq_edgeConeResMap f J.cone J.base_eq
      (B.hemiTgt n).cone (B.hemiTgt n).base_eq (B.hemiTgt n).isLimit (pathToJoin n)
      (pathProj n) (fibJoinBase n) (fibJoinProj_base n) (hemiTgtBase n) (hemiTgtBase_proj n)
      (pathBase n) hBase m
open ArrowConeBundle
theorem composeFirst {R K : SSet.{u}} {π : R ⟶ (Δ[1] : SSet.{u})} {ρ : K ⟶ (Δ[1] : SSet.{u})}
    (J U : EdgeLimitCone f π) (V : EdgeLimitCone f ρ)
    (k : K ⟶ R) (w : k ≫ π = ρ)
    (r : R _⦋0⦌) (hr : π.app (op ⦋0⦌) r = stdSimplex.obj₀Equiv.symm 0)
    (a : K _⦋0⦌) (ha : ρ.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm 0)
    (hk : k.app (op ⦋0⦌) a = r) :
    (edgeLimitConeIso J U r hr).hom ≫ U.res V k w r hr a ha hk = J.res V k w r hr a ha hk := by
  dsimp only [edgeLimitConeIso,asIso_hom,EdgeLimitCone.res]
  erw [edgeConeResMap_comp f J.cone J.base_eq U.cone U.base_eq U.isLimit V.cone V.base_eq V.isLimit (𝟙 R) (Category.id_comp π) k w r hr r hr a ha rfl hk]
  exact edgeConeResMap_congr f _ _ _ _ _ (Category.comp_id k) _ _ _ _ _ _ _ _

theorem pathComposition (J : EdgeLimitCone f (fibJoinProj n)) (B : ArrowConeBundle f) :
    (edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)).hom ≫
      (B.fibJoinToArrowIso n).hom ≫ (B.fibArrowToHemiTgtIso n).hom =
    J.res (B.hemiTgt n) (pathToJoin n) (pathProj n) (fibJoinBase n) (fibJoinProj_base n)
      (hemiTgtBase n) (hemiTgtBase_proj n) (pathBase n) := by
  refine Eq.trans (congrArg ((edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)).hom ≫ ·)
    ?_) (composeFirst f J (B.fibJoin n) (B.hemiTgt n) (pathToJoin n) (pathProj n)
      (fibJoinBase n) (fibJoinProj_base n) (hemiTgtBase n) (hemiTgtBase_proj n) (pathBase n))
  exact edgeConeResMap_comp f _ _ _ _ (B.fibArrow n).isLimit _ _ (B.hemiTgt n).isLimit
    (fibArrowToJoin n) (fibArrowToJoin_proj n) (hemiTgtToFibArrow n) (collapseProj n)
    (fibJoinBase n) (fibJoinProj_base n) (fibArrowBase n) (fibArrowBase_proj n)
    (hemiTgtBase n) (hemiTgtBase_proj n) (fibArrowToJoin_base n) (hemiTgtToFibArrow_base n)
set_option backward.isDefEq.respectTransparency false in
theorem chosenEndpoint (υ : SphereTruncation (overcategoryVertex f) n)
    (J : EdgeLimitCone f (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const y) υ.cone = J.cone)
    (k : targetOver f n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hk : nativeTargetIncl f n ≫ k = evaluatedSphereToRepresentable f n υ)
    (he : categoricalEquivalences k.left) (B : ArrowConeBundle f) :
    let proj := boundarySliceToSource f
    let w := (hemiTgtOverIso f n).hom.app (op ⦋0⦌) (coneSliceVertex (B.hemiTgt n).cone (B.hemiTgt n).base_eq)
    ∃ (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) w)))
      (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex υ.evaluation)))))
      (hw : proj.app (op ⦋0⦌) ((targetOver f n).hom.app (op ⦋0⦌) w) = B.hemiTgtVertex n)
      (hv : J.eval (fibJoinBase n) (fibJoinProj_base n) =
        proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation)),
      ((edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)).hom ≫
        (B.fibJoinToArrowIso n).hom ≫ (B.fibArrowToHemiTgtIso n).hom) ≫
        homMapEq proj hw.symm rfl (terminalTarget k tk tv).hom =
          eqToHom (congrArg HomotopyCategory.mk hv) := by
  intro proj w
  obtain ⟨m,hz,hw,hm⟩ := pathMap f n υ J hJ B
  obtain ⟨tk,tv,hv,ht⟩ := moveFromJoined f n υ k hk he B
  refine ⟨tk,tv,hw,hz.symm.trans (congrArg (proj.app (op ⦋0⦌)) hv),?_⟩
  have q := projectedTerminal (targetOver f n).hom proj m (terminalTarget k tk tv).hom
    hz hw hv (ht m)
  erw [hm,← pathComposition f n J B] at q
  exact q
end RelativeHomotopySequence
end
end HigherToposTheory
end

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

open RelativeHomotopyDeltaComparison
open ArrowConeBundle
theorem reverseEndpoint {A : Type*} [Category A] {a b c d e : A}
    (i : a ≅ b) (j : b ≅ c) (l : c ≅ d) (t : d ≅ e) (h : a = e)
    (w : (i.hom ≫ j.hom ≫ l.hom) ≫ t.hom = eqToHom h) :
    t.symm ≪≫ l.symm ≪≫ j.symm = eqToIso h.symm ≪≫ i := by
  apply Iso.ext
  apply (cancel_epi (i.hom ≫ j.hom ≫ l.hom ≫ t.hom)).1
  rw [Category.assoc,Category.assoc] at w
  rw [w, Iso.trans_hom (eqToIso h.symm),eqToIso.hom,eqToHom_trans_assoc,eqToHom_refl,
    Category.id_comp,← w]
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,
    Category.comp_id]
theorem exactEndpoint {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex f) n)
    (J : EdgeLimitCone f (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const y) υ.cone = J.cone)
    (k : targetOver f n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hk : nativeTargetIncl f n ≫ k = evaluatedSphereToRepresentable f n υ)
    (he : categoricalEquivalences k.left) (B : ArrowConeBundle f) :
    let proj := boundarySliceToSource f
    let w := (hemiTgtOverIso f n).hom.app (op ⦋0⦌) (coneSliceVertex (B.hemiTgt n).cone (B.hemiTgt n).base_eq)
    ∀ (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) w)))
      (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex υ.evaluation)))))
      (hw : proj.app (op ⦋0⦌) ((targetOver f n).hom.app (op ⦋0⦌) w) = B.hemiTgtVertex n)
      (t : HomotopyCategory.mk (B.hemiTgtVertex n) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation))),
      homMapEq proj hw.symm rfl (terminalTarget k tk tv).hom = t.hom →
      ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
        t.symm ≪≫ (B.fibArrowToHemiTgtIso n).symm ≪≫ (B.fibJoinToArrowIso n).symm =
        eqToIso (congrArg HomotopyCategory.mk hv) ≪≫ edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n) := by
  intro proj w tk tv hw t ht
  obtain ⟨tk',tv',_,hv,q⟩ := chosenEndpoint f n υ J hJ k hk he B
  have hk' : tk' = tk := Subsingleton.elim _ _
  have hv' : tv' = tv := Subsingleton.elim _ _
  subst tk' tv'
  erw [ht] at q
  exact ⟨hv.symm,reverseEndpoint _ _ _ t (congrArg HomotopyCategory.mk hv) q⟩
end
end HigherToposTheory
end
