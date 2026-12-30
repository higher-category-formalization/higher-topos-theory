module

import HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter6.PointedCotensorMaps
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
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
import all HigherToposTheory.Chapter6.OriginalHemisphere.TargetEvaluationCoherentInverse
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

namespace RelativeHomotopyActionReconciliation
namespace Degree
variable (n : ℕ)
private def evaluatedProductToCotensorSliceProdCone {D : SSet.{u + 1}} [D.Quasicategory]
    {a b : D _⦋0⦌} {e : Edge a b} (τ : SphereTruncation b (n+1))
    (P : BoundarySourceProduct e τ) :
    SliceProdCone e (cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex (n+1))) :=
  overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ ▸
    evaluatedProductToSliceProdCone P

private theorem overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁
    {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌} {e : Edge a b}
    (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ) :
    overcategoryVertex (evaluatedProductToCotensorSliceProdCone n τ P).ev₁ =
      overcategoryVertex P.evaluation := by
  have hAux : ∀ {w₁ w₂ : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌} (hw : w₁ = w₂)
      (Q : SliceProdCone e w₁), overcategoryVertex (hw ▸ Q : SliceProdCone e w₂).ev₁ =
      overcategoryVertex Q.ev₁ := by
    rintro w₁ _ rfl Q; rfl
  exact (hAux (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
    (evaluatedProductToSliceProdCone P)).trans
    (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P)

private theorem evaluatedProductToCotensorSliceProdCone_ev₂_edge
    {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌} {e : Edge a b}
    (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ) :
    (evaluatedProductToCotensorSliceProdCone n τ P).ev₂.edge = (evaluatedProductFst P).edge := by
  have hAux : ∀ {w₁ w₂ : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌} (hw : w₁ = w₂)
      (Q : SliceProdCone e w₁), (hw ▸ Q : SliceProdCone e w₂).ev₂.edge = Q.ev₂.edge := by
    rintro w₁ _ rfl Q; rfl
  exact hAux (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
    (evaluatedProductToSliceProdCone P)
private abbrev rawFst {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) :
    hemisphereSource e n ⟶ simplicialOvercategory (SSet.const b : Sphere.{u} n ⟶ D) :=
  pullback.fst (simplicialOvercategoryRestrict (lowerSphere n) (SSet.comp_const _ b)) (cylinderTop e (Lower n))

private theorem rawHemiProjection {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) :
    (sourceOver e n).hom ≫ simplicialOvercategoryProjection (pointClass (overcategoryVertex e)) =
      rawFst n e ≫ coneEvaluation b (sphereLast n) := by
  change (hemisphereSourceEvaluation e n ≫ (nativeBaseIso e).inv) ≫ _ = _
  rw [Category.assoc, ← nativeBaseIso_projection e, ← Category.assoc (nativeBaseIso e).inv,
    (nativeBaseIso e).inv_hom_id, Category.id_comp, ← hemisphereSourceComparison_projection e n,
    Category.assoc, ← pullback.condition]
  dsimp only [hemisphereSourceComparison]
  rw [pullback.lift_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem rawRestrictions {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :
    let eSrc := RelativeHomotopyDeltaComparison.hemiSrcOverIso e n
    let R_sp := simplicialOvercategoryRestrict (pullToHemiSrc n)
      (edgeDiagram_precomp e _ (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _))
    let resInl := simplicialOvercategoryRestrict (pullPointInl (boundaryLastVertex.{u + 1} (n+1)))
      (pullPointInl_comp_edgeDiagram e (boundaryLastVertex (n+1)))
    let resInr := simplicialOvercategoryRestrict
      (arrowShapeInr (SSet.const (boundaryLastVertex.{u + 1} (n+1)) : (Δ[0] : SSet.{u + 1}) ⟶ Sphere n))
      (pullPointInr_comp_edgeDiagram e (boundaryLastVertex (n+1)))
    R_sp ≫ resInl = eSrc.hom ≫ hemisphereSourceEvaluation e n ∧
    R_sp ≫ resInr = eSrc.hom ≫ rawFst n e := by
  intro eSrc R_sp resInl resInr
  have hInlSp : pullPointInl (boundaryLastVertex.{u + 1} (n+1)) ≫ pullToHemiSrc n =
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        (lowerPoint.{u + 1} n ▷ (Δ[1] : SSet.{u + 1})) ≫ arrowShapeInl (lowerSphere.{u + 1} n) := by
    dsimp only [pullPointInl, pullToHemiSrc, arrowShapeMap, ptProdIso]
    rw [Category.assoc, pushout.inl_desc]
  have hResInl : R_sp ≫ resInl = eSrc.hom ≫ hemisphereSourceEvaluation e n := by
    dsimp only [R_sp, resInl, eSrc, RelativeHomotopyDeltaComparison.hemiSrcOverIso,
      RelativeHomotopyDeltaComparison.arrowShapeOverIso, hemisphereSourceEvaluation,
      cylinderEvaluation, cylinderRestrict]
    rw [(RelativeHomotopyDeltaComparison.arrowShapeOver_isPullback e (lowerSphere n)).isoPullback_hom_snd_assoc]
    rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq,
      simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr hInlSp _ _
  have hInrSp : arrowShapeInr (SSet.const (boundaryLastVertex.{u + 1} (n+1)) :
        (Δ[0] : SSet.{u + 1}) ⟶ Sphere n) ≫ pullToHemiSrc n =
      arrowShapeInr (lowerSphere.{u + 1} n) := by
    dsimp only [pullToHemiSrc, arrowShapeMap]
    rw [pushout.inr_desc, Category.id_comp]
  have hResInr : R_sp ≫ resInr = eSrc.hom ≫ pullback.fst _ _ := by
    dsimp only [R_sp, resInr, eSrc, RelativeHomotopyDeltaComparison.hemiSrcOverIso,
      RelativeHomotopyDeltaComparison.arrowShapeOverIso]
    rw [(RelativeHomotopyDeltaComparison.arrowShapeOver_isPullback e (lowerSphere n)).isoPullback_hom_fst]
    rw [simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr hInrSp _ _
  exact ⟨hResInl, hResInr⟩

set_option backward.isDefEq.respectTransparency false in
private theorem rawSphereFrom {D : SSet.{u}} [D.Quasicategory] {b : D _⦋0⦌}
    (τ : SphereTruncation b (n+1)) (z : (simplicialOvercategory τ.cone) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const b : Sphere.{u} n ⟶ D)) _⦋0⦌)
    (w : (pointRepresentable (overcategoryVertex τ.evaluation)).left _⦋0⦌)
    (hv : v = (sphereConeRestriction τ).app (op ⦋0⦌) z)
    (hw : (sphereConeToRepresentable τ).app (op ⦋0⦌) z = w)
    (t : IsTerminal (HomotopyCategory.mk (coneSliceVertex τ.cone τ.cone_restrict)))
    (t' : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex τ.evaluation)))))
    (i : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌)
    (hi : i = (coneEvaluation b (sphereLast n)).app (op ⦋0⦌) v) :
    ∃ hi' : i = (simplicialOvercategoryProjection (pointClass (overcategoryVertex τ.evaluation))).app
        (op ⦋0⦌) w,
      homMapEq (coneEvaluation b (sphereLast n)) hi
        (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex (n+1)))
        (t.from (HomotopyCategory.mk v)) =
      homMapEq (simplicialOvercategoryProjection (pointClass (overcategoryVertex τ.evaluation)))
        hi' (pointProjection_vertex (Edge.id _)) (t'.from (HomotopyCategory.mk w)) ≫
      eqToHom (congrArg HomotopyCategory.mk (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)) := by
  let y := foldedConeVertex τ.cone
  have hy : (sphereConeRestriction τ).app (op ⦋0⦌) y = coneSliceVertex τ.cone τ.cone_restrict :=
    foldedConeVertex_restrict τ.cone_restrict
  have hy' : (sphereConeToRepresentable τ).app (op ⦋0⦌) y =
      overcategoryVertex (Edge.id (overcategoryVertex τ.evaluation)) :=
    foldedConeVertex_edge τ.evaluation (sphereLast n) τ.evaluation_eq.symm
  exact rawTerminalSquare (sphereConeToRepresentable_projection τ).symm hv hy hw hy' hi
    (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex (n+1)))
    (pointProjection_vertex (Edge.id _)) (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
    t t' ((rawTerminalLift (sphereConeToRepresentable_trivialKanFibrations τ) hy'
      (overcategoryVertex_id_final _)).from (HomotopyCategory.mk z))

-- Identifying the first projection unfolds both chosen sections of the cone comparisons.
set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawSourceLifts {D : SSet.{u}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ) :
    let idP := overcategoryVertex (Edge.id (overcategoryVertex P.evaluation))
    let sComp := (sourceRepresentableComparisonData e n τ P).val
    let v₀ := sComp.left.app (op ⦋0⦌) idP
    ∃ (x : (simplicialOvercategory P.cone) _⦋0⦌) (z : (simplicialOvercategory τ.cone) _⦋0⦌),
      (productConeToRepresentable P).app (op ⦋0⦌) x = idP ∧
      (sphereConeToRepresentable τ).app (op ⦋0⦌) z =
        (productConeToPair P ≫ pullback.fst _ _).app (op ⦋0⦌) x ∧
      (rawFst n e).app (op ⦋0⦌) v₀ = (sphereConeRestriction τ).app (op ⦋0⦌) z := by
  intro idP sComp v₀
  let ev := coneEvaluation b (sphereLast n)
  let v := edgeTargetSlice e
  let Q := Over.mk (productConeToPair P ≫ pullback.snd _ _)
  let rP : Q ⟶ pointRepresentable (overcategoryVertex P.evaluation) :=
    Over.homMk _ (productConeToRepresentable_projection P)
  let rSec := (overSection rP (productConeToRepresentable_trivialKanFibrations P)).val
  let O := Over.mk (sphereConeRestriction τ ≫ ev)
  let rτ : O ⟶ pointRepresentable (overcategoryVertex τ.evaluation) :=
    Over.homMk (sphereConeToRepresentable τ) (sphereConeToRepresentable_projection τ)
  let rτSec := (overSection rτ (sphereConeToRepresentable_trivialKanFibrations τ)).val
  let x₀ : (simplicialOvercategory P.cone) _⦋0⦌ := rSec.left.app (op ⦋0⦌) idP
  let w₀ : (pointRepresentable (overcategoryVertex τ.evaluation)).left _⦋0⦌ :=
    (productConeToPair P ≫ pullback.fst _ _).app (op ⦋0⦌) x₀
  let z₀ : (simplicialOvercategory τ.cone) _⦋0⦌ := rτSec.left.app (op ⦋0⦌) w₀
  refine ⟨x₀, z₀, ?_, ?_, ?_⟩
  · exact rawSectionApp rP (productConeToRepresentable_trivialKanFibrations P) idP
  · exact rawSectionApp rτ (sphereConeToRepresentable_trivialKanFibrations τ) w₀
  let t : sourceOver e n ⟶ Over.mk (pullback.snd ev v ≫ (nativeBaseIso e).inv) :=
    Over.homMk (hemisphereSourceComparison e n) (by
      change _ ≫ (pullback.snd ev v ≫ (nativeBaseIso e).inv) =
        hemisphereSourceEvaluation e n ≫ (nativeBaseIso e).inv
      rw [← Category.assoc, hemisphereSourceComparison_projection])
  have hT : sComp.left ≫ hemisphereSourceComparison e n =
      rSec.left ≫ productConeToPair P ≫ (sourcePairComparisonData e n τ).val.left := by
    exact rawSectionComp t (hemisphereSourceComparison_trivialKanFibrations e n) rSec.left
      (productConeToPair P) (sourcePairComparisonData e n τ).val.left
  have hCompFst : sComp.left ≫ rawFst n e =
      rSec.left ≫ productConeToPair P ≫ pullback.fst _ _ ≫ rτSec.left ≫ sphereConeRestriction τ := by
    have h1 : pullback.fst (simplicialOvercategoryRestrict (lowerSphere n) (SSet.comp_const _ b))
          (cylinderTop e (Lower n)) =
        hemisphereSourceComparison e n ≫ pullback.fst ev v := by
      dsimp only [hemisphereSourceComparison]; rw [pullback.lift_fst]
    refine rawSectionFst hT h1 ?_
    let s : O ⟶ Over.mk ev := Over.homMk (sphereConeRestriction τ) rfl
    let p := simplicialOvercategoryProjection (pointClass (overcategoryVertex e))
    let k : pullback ev p ⟶ pullback ev v :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (nativeBaseIso e).hom) (by
        rw [Category.assoc, nativeBaseIso_projection, pullback.condition])
    exact rawPairFst p v ev (rτSec ≫ s) k (pullback.lift_fst _ _ _)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hCompFst (op ⦋0⦌)) idP

private theorem rawSourceEvaluation {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ)
    (t : IsTerminal (HomotopyCategory.mk (coneSliceVertex τ.cone τ.cone_restrict))) :
    let idP := overcategoryVertex (Edge.id (overcategoryVertex P.evaluation))
    let v₀ := (sourceRepresentableComparisonData e n τ P).val.left.app (op ⦋0⦌) idP
    let Q := evaluatedProductToCotensorSliceProdCone n τ P
    ∀ (h : P.apex = (coneEvaluation b (sphereLast n)).app (op ⦋0⦌) ((rawFst n e).app (op ⦋0⦌) v₀))
      (ha : P.apex = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q.cone)),
      homMapEq (coneEvaluation b (sphereLast n)) h
        (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex (n+1)))
        (t.from (HomotopyCategory.mk ((rawFst n e).app (op ⦋0⦌) v₀))) =
      eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk Q.ev₂ := by
  intro idP v₀ Q h ha
  obtain ⟨x, z, hx, hw, hv⟩ := rawSourceLifts n e τ P
  let t' := (RelativeHomotopyDeltaComparison.isTerminal_overcategoryVertex_id
    (overcategoryVertex τ.evaluation)).some
  obtain ⟨hi, he⟩ := rawSphereFrom n τ z _ _ hv hw t t' P.apex h
  refine he.trans ?_
  rw [rawProductFrom P x hx t' hi]
  have hh := RelativeHomotopyDeltaComparison.homMk_eq_of_edge_eq' ha
    (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
    (evaluatedProductFst P) Q.ev₂ (evaluatedProductToCotensorSliceProdCone_ev₂_edge n τ P).symm
  rw [hh, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

-- The two restrictions of the pull shape are compatible with hemisphere evaluation.
private abbrev rawPullLeft {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :=
  simplicialOvercategoryRestrict (pullPointInl (boundaryLastVertex.{u + 1} (n+1)))
    (pullPointInl_comp_edgeDiagram e (boundaryLastVertex (n+1))) ≫ (nativeBaseIso e).inv

private abbrev rawPullRight {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :=
  simplicialOvercategoryRestrict
    (arrowShapeInr (SSet.const (boundaryLastVertex.{u + 1} (n+1)) : (Δ[0] : SSet.{u + 1}) ⟶ Sphere n))
    (pullPointInr_comp_edgeDiagram e (boundaryLastVertex (n+1)))

private abbrev rawPullRestrict {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :=
  simplicialOvercategoryRestrict (pullToHemiSrc n)
    (edgeDiagram_precomp e _ (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem rawPullProjection {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :
    rawPullLeft n e ≫ simplicialOvercategoryProjection (pointClass (overcategoryVertex e)) =
      rawPullRight n e ≫ coneEvaluation b (sphereLast n) := by
  rw [rawPullLeft, Category.assoc, ← nativeBaseIso_projection e, ← Category.assoc (nativeBaseIso e).inv,
    (nativeBaseIso e).inv_hom_id, Category.id_comp]
  dsimp only [rawPullRight, edgeTargetSlice, coneEvaluation]
  rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
  exact simplicialOvercategoryRestrict_congr (δ_zero_comp_pullPointInl (boundaryLastVertex (n+1))) _ _

private abbrev rawHemiVertex {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) (B : ArrowConeBundle e) :=
  (RelativeHomotopyDeltaComparison.hemiSrcOverIso e n).hom.app (op ⦋0⦌)
    (coneSliceVertex (B.hemiSrc n).cone (B.hemiSrc n).base_eq)

private theorem rawLeftVertex {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) (B : ArrowConeBundle e) :
    (sourceOver e n).hom.app (op ⦋0⦌) (rawHemiVertex n e B) =
      (rawPullLeft n e).app (op ⦋0⦌) ((rawPullRestrict n e).app (op ⦋0⦌)
        (coneSliceVertex (B.hemiSrc n).cone (B.hemiSrc n).base_eq)) := by
  exact congrArg ((nativeBaseIso e).inv.app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (rawRestrictions n e).1.symm (op ⦋0⦌))
      (coneSliceVertex (B.hemiSrc n).cone (B.hemiSrc n).base_eq))

section RawComparison
variable {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
  (e : Edge a b) (B : ArrowConeBundle e) (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ)

private abbrev rawPullTarget :=
  overVertexEdgeStruct (overcategoryVertex e) (pullShapeSliceVert e (boundaryLastVertex (n+1)) (B.pull (n+1)))

private abbrev rawPullMap :=
  (isTerminal_coneSliceVertex (B.pull (n+1)).base_eq (B.pull (n+1)).isLimit).some.from
    (HomotopyCategory.mk ((rawPullRestrict n e).app (op ⦋0⦌)
      (coneSliceVertex (B.hemiSrc n).cone (B.hemiSrc n).base_eq)))

private def rawSliceMap :
    HomotopyCategory.mk ((sourceOver e n).hom.app (op ⦋0⦌) (rawHemiVertex n e B)) ⟶
      HomotopyCategory.mk (overcategoryVertex (rawPullTarget n e B)) :=
  homMapEq (rawPullLeft n e) (rawLeftVertex n e B)
    (overcategoryVertex_overVertexEdgeStruct _ _).symm (rawPullMap n e B)

private abbrev rawEvalAt (v : (sourceOver e n).left _⦋0⦌) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (rawHemiProjection n e) (op ⦋0⦌)) v

private abbrev rawSphereTerminal :=
  ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_coneSliceVertex τ.isLimit τ.cone_restrict)).isTerminal_homotopyCategory.some

private theorem rawPullEvaluation :
    homMapEq (simplicialOvercategoryProjection (pointClass (overcategoryVertex e))) rfl
      (pointProjection_vertex (rawPullTarget n e B)) (rawSliceMap n e B) ≫
      pullShapeEvalToCotensor e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit (B.pull (n+1)) =
    homMapEq (coneEvaluation b (sphereLast n)) (rawEvalAt n e (rawHemiVertex n e B))
      (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex (n+1)))
      ((rawSphereTerminal n τ).from (HomotopyCategory.mk ((rawFst n e).app (op ⦋0⦌) (rawHemiVertex n e B)))) := by
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app (rawRestrictions n e).2 (op ⦋0⦌))
    (coneSliceVertex (B.hemiSrc n).cone (B.hemiSrc n).base_eq)
  exact rawTerminalNaturality (rawPullProjection n e) (rawLeftVertex n e B)
    (overcategoryVertex_overVertexEdgeStruct _ _).symm hr.symm rfl rfl
    (pointProjection_vertex (rawPullTarget n e B)) (rawEvalAt n e (rawHemiVertex n e B))
    (projection_pullShapeSliceVert e (boundaryLastVertex (n+1)) (B.pull (n+1))).symm
    (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex (n+1)))
    (rawSphereTerminal n τ) (rawPullMap n e B)

private abbrev rawStart :=
  (sourceRepresentableComparisonData e n τ P).val.left.app (op ⦋0⦌)
    (overcategoryVertex (Edge.id (overcategoryVertex P.evaluation)))

private theorem rawStartVertex :
    overcategoryVertex P.evaluation = (sourceOver e n).hom.app (op ⦋0⦌) (rawStart n e τ P) :=
  (pointProjection_vertex (Edge.id _)).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sourceRepresentableComparisonData e n τ P).val.w (op ⦋0⦌))
        (overcategoryVertex (Edge.id (overcategoryVertex P.evaluation)))).symm

private theorem rawApex :
    P.apex = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (evaluatedProductToCotensorSliceProdCone n τ P).cone) :=
  (pointProjection_vertex P.evaluation).symm.trans
    ((congrArg ((simplicialOvercategoryProjection (pointClass (overcategoryVertex e))).app (op ⦋0⦌))
      (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
      (pointProjection_vertex _))

-- The second leg determines the map to the slice product. Projecting its equality
-- to the source slice will identify the exact comparison used by the group law.
private abbrev rawChart :=
  (exists_pullShapeToSliceProdIso e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit
    (evaluatedProductToCotensorSliceProdCone n τ P) (B.pull (n+1))).choose

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawSliceComparison
    (α : HomotopyCategory.mk (rawStart n e τ P) ⟶ HomotopyCategory.mk (rawHemiVertex n e B)) :
    homMapEq (sourceOver e n).hom (rawStartVertex n e τ P) rfl α ≫ rawSliceMap n e B ≫
        (rawChart n e B τ P).hom =
      eqToHom (congrArg HomotopyCategory.mk
        (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm) := by
  let Q := evaluatedProductToCotensorSliceProdCone n τ P
  let π := simplicialOvercategoryProjection (pointClass (overcategoryVertex e))
  let s := homMapEq (sourceOver e n).hom (rawStartVertex n e τ P) rfl α
  have he : sliceSourceHom (rawChart n e B τ P).hom ≫ homMk Q.ev₂ =
      pullShapeEvalToCotensor e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit (B.pull (n+1)) :=
    (exists_pullShapeToSliceProdIso e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit Q (B.pull (n+1))).choose_spec
  have hi := (pointProjection_vertex P.evaluation).symm.trans
    ((congrArg (π.app (op ⦋0⦌)) (rawStartVertex n e τ P)).trans (rawEvalAt n e (rawStart n e τ P)))
  have hb := rawTerminalNaturality (rawHemiProjection n e) (rawStartVertex n e τ P) rfl rfl rfl
    (pointProjection_vertex P.evaluation).symm rfl hi (rawEvalAt n e (rawHemiVertex n e B)).symm
    (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex (n+1))) (rawSphereTerminal n τ) α
  apply Q.isLimit.eq_of_sliceSourceHom_comp_eq Q.base_eq Q.hev₁ Q.hev₂
  exact rawSliceUnique s (rawSliceMap n e B) (rawChart n e B τ P).hom
    (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm
    (rawApex n e τ P) _ _ rfl he (rawPullEvaluation n e B τ)
    (hb.trans (rawSourceEvaluation n e τ P (rawSphereTerminal n τ) hi (rawApex n e τ P)))

omit [D.Quasicategory] in
private theorem rawTargetVertex :
    (iterSliceToSource e).app (op ⦋0⦌) (overcategoryVertex (rawPullTarget n e B)) = B.pullVertex (n+1) := by
  rw [rawPullTarget, overcategoryVertex_overVertexEdgeStruct]
  exact iterSliceToSource_pullShapeSliceVert e (boundaryLastVertex (n+1)) (B.pull (n+1))

set_option backward.isDefEq.respectTransparency false in
private theorem rawMapRestriction
    (h : (iterSliceToSource e).app (op ⦋0⦌)
      ((sourceOver e n).hom.app (op ⦋0⦌) (rawHemiVertex n e B)) = B.hemiSrcVertex n) :
    homMapEq (iterSliceToSource e) h.symm (rawTargetVertex n e B) (rawSliceMap n e B) =
      (B.hemiSrcToPullIso n).hom := by
  have hComp : rawPullLeft n e ≫ iterSliceToSource e =
      simplicialOvercategoryRestrict (SSet.const (pullBase (n+1)))
        (const_edgeDiagram_eq e (pullBase (n+1)) (pullBase_proj (n+1))) := by
    dsimp only [iterSliceToSource, RelativeHomotopySequence.edgeSourceSlice, rawPullLeft]
    rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, (nativeBaseIso e).inv_hom_id,
      Category.id_comp, simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr (δ_one_comp_pullPointInl (boundaryLastVertex (n+1))) _ _
  have hBase := (edgeConeEval_restrict e (pullToHemiSrc n)
    (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (B.hemiSrc n).cone (B.hemiSrc n).base_eq (pullBase (n+1)) (pullBase_proj (n+1))
    (hemiSrcBase n) (hemiSrcBase_proj n) (pullToHemiSrc_base n)).symm
  exact (homMapEq_comp (rawPullLeft n e) (iterSliceToSource e)
    (rawLeftVertex n e B) (overcategoryVertex_overVertexEdgeStruct _ _).symm h.symm
    (rawTargetVertex n e B) (rawPullMap n e B)).trans
    ((homMapEq_congr hComp _ _ hBase rfl (rawPullMap n e B)).trans
      (homMapEq_eq_edgeConeResMap e (B.hemiSrc n).cone (B.hemiSrc n).base_eq
        (B.pull (n+1)).cone (B.pull (n+1)).base_eq (B.pull (n+1)).isLimit (pullToHemiSrc n)
        (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
        (hemiSrcBase n) (hemiSrcBase_proj n) (pullBase (n+1)) (pullBase_proj (n+1))
        (pullToHemiSrc_base n) hBase (rawPullMap n e B)))

set_option backward.isDefEq.respectTransparency false in
private theorem rawChartComparison
    (α : HomotopyCategory.mk (rawStart n e τ P) ⟶ HomotopyCategory.mk (rawHemiVertex n e B))
    (h : (RelativeHomotopyDeltaComparison.boundarySliceToSource e).app (op ⦋0⦌)
      ((sourceOver e n).hom.app (op ⦋0⦌) (rawHemiVertex n e B)) = B.hemiSrcVertex n) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let s := homMapEq (sourceOver e n).hom (rawStartVertex n e τ P) rfl α
    let Q := evaluatedProductToCotensorSliceProdCone n τ P
    homMapEq proj rfl h s ≫ (B.hemiSrcToPullIso n).hom =
      eqToHom (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≫
      (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit Q (B.pull (n+1))).inv := by
  intro proj s Q
  let F := iterSliceToSource e
  have h' := (boundarySliceToSource_eq_iterSliceToSource_app e _).symm.trans h
  have hi := boundarySliceToSource_eq_iterSliceToSource_app e (overcategoryVertex P.evaluation)
  have hs : homMapEq proj rfl h s = homMapEq F hi h' s :=
    homMapEq_congr (boundarySliceToSource_eq_iterSliceToSource e) rfl h hi h' s
  have hc : homMapEq F (rawTargetVertex n e B).symm rfl (rawChart n e B τ P).hom =
      (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit Q (B.pull (n+1))).hom := rfl
  apply (Iso.eq_comp_inv _).2
  rw [hs, ← rawMapRestriction n e B h', ← hc, Category.assoc, homMapEq_comp_hom,
    homMapEq_comp_hom, rawSliceComparison n]
  exact rawMapCast F (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm
    hi rfl ((congrArg (proj.app (op ⦋0⦌))
      (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
      (boundarySliceToSource_eq_iterSliceToSource_app e _))

end RawComparison

-- The middle arrow of the represented native boundary is hemisphere restriction.
private abbrev rawRestriction {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) :
    sourceOver e n ⟶ targetOver e n := Over.homMk (hemisphereRestriction e n) (by
  change _ ≫ (hemisphereTargetEvaluation e n ≫ (nativeBaseIso e).inv) =
    hemisphereSourceEvaluation e n ≫ (nativeBaseIso e).inv
  rw [← Category.assoc, hemisphereRestriction_evaluation])

private abbrev rawTargetHemiVertex {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) (B : ArrowConeBundle e) :=
  (RelativeHomotopyDeltaComparison.hemiTgtOverIso e n).hom.app (op ⦋0⦌)
    (coneSliceVertex (B.hemiTgt n).cone (B.hemiTgt n).base_eq)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawMiddle {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e)
    (t₂ : IsTerminal (HomotopyCategory.mk (rawTargetHemiVertex n e B))) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let v₁ : (sourceOver e n).left _⦋0⦌ := rawHemiVertex n e B
    let v₂ : (targetOver e n).left _⦋0⦌ := rawTargetHemiVertex n e B
    let r := rawRestriction n e
    ∀ (hw : (sourceOver e n).hom.app (op ⦋0⦌) v₁ =
        (targetOver e n).hom.app (op ⦋0⦌) (r.left.app (op ⦋0⦌) v₁))
      (hSrcVertex : proj.app (op ⦋0⦌) ((sourceOver e n).hom.app (op ⦋0⦌) v₁) = B.hemiSrcVertex n)
      (hTgtVertex : proj.app (op ⦋0⦌) ((targetOver e n).hom.app (op ⦋0⦌) v₂) = B.hemiTgtVertex n),
      homMapEq proj hSrcVertex.symm hTgtVertex
        (homMapEq (targetOver e n).hom
          hw rfl
          (t₂.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) v₁)))) =
      (B.hemiSrc n).res (B.hemiTgt n) (hemiTgtToHemiSrc n)
        (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
        (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
        (hemiTgtToHemiSrc_base n) := by
  intro proj v₁ v₂ r hw hSrcVertex hTgtVertex
  let eTgt := RelativeHomotopyDeltaComparison.hemiTgtOverIso e n
  let cSrc := coneSliceVertex (B.hemiSrc n).cone (B.hemiSrc n).base_eq
  let cTgt := coneSliceVertex (B.hemiTgt n).cone (B.hemiTgt n).base_eq
  have hTgtEval : eTgt.hom ≫ (targetOver e n).hom ≫ proj =
      simplicialOvercategoryRestrict (SSet.const (hemiTgtBase n))
        (const_edgeDiagram_eq e (hemiTgtBase n) (hemiTgtBase_proj n)) := by
    have hBase : (targetOver e n).hom ≫ proj =
        hemisphereTargetEvaluation e n ≫ RelativeHomotopyBoundary.edgeSourceSlice e := by
      change (hemisphereTargetEvaluation e n ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ RelativeHomotopyBoundary.edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hBase]
    exact RelativeHomotopyDeltaComparison.hemiTgtOverIso_comp_targetEval e n
  let R_hemi := simplicialOvercategoryRestrict (hemiTgtToHemiSrc n)
    (edgeDiagram_precomp e _ (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _))
  let tC := (isTerminal_coneSliceVertex (B.hemiTgt n).base_eq (B.hemiTgt n).isLimit).some
  have hObjR : r.left.app (op ⦋0⦌) v₁ = eTgt.hom.app (op ⦋0⦌) (R_hemi.app (op ⦋0⦌) cSrc) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (RelativeHomotopyDeltaComparison.hemiSrcOverIso_comp_hemisphereRestriction e n) (op ⦋0⦌)) cSrc
  let m := tC.from (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc))
  have hm : t₂.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) v₁)) =
      homMapEq eTgt.hom hObjR rfl m := t₂.hom_ext _ _
  have hBase := (edgeConeEval_restrict e (hemiTgtToHemiSrc n)
    (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (B.hemiSrc n).cone (B.hemiSrc n).base_eq
    (hemiTgtBase n) (hemiTgtBase_proj n) (hemiSrcBase n) (hemiSrcBase_proj n)
    (hemiTgtToHemiSrc_base n)).symm
  rw [hm]
  rw [homMapEq_comp, homMapEq_comp, homMapEq_congr hTgtEval _ _ hBase rfl]
  exact homMapEq_eq_edgeConeResMap e (B.hemiSrc n).cone (B.hemiSrc n).base_eq
    (B.hemiTgt n).cone (B.hemiTgt n).base_eq (B.hemiTgt n).isLimit (hemiTgtToHemiSrc n)
    (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
    (hemiTgtToHemiSrc_base n) hBase m

private theorem rawEndpoints {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) (B : ArrowConeBundle e) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    proj.app (op ⦋0⦌) ((sourceOver e n).hom.app (op ⦋0⦌) (rawHemiVertex n e B)) = B.hemiSrcVertex n ∧
    proj.app (op ⦋0⦌) ((targetOver e n).hom.app (op ⦋0⦌) (rawTargetHemiVertex n e B)) = B.hemiTgtVertex n := by
  intro proj
  let eSrc := RelativeHomotopyDeltaComparison.hemiSrcOverIso e n
  let eTgt := RelativeHomotopyDeltaComparison.hemiTgtOverIso e n
  let cSrc := coneSliceVertex (B.hemiSrc n).cone (B.hemiSrc n).base_eq
  let cTgt := coneSliceVertex (B.hemiTgt n).cone (B.hemiTgt n).base_eq
  have hSrcEval : eSrc.hom ≫ (sourceOver e n).hom ≫ proj =
      simplicialOvercategoryRestrict (SSet.const (hemiSrcBase n))
        (const_edgeDiagram_eq e (hemiSrcBase n) (hemiSrcBase_proj n)) := by
    have hBase : (sourceOver e n).hom ≫ proj =
        hemisphereSourceEvaluation e n ≫ RelativeHomotopyBoundary.edgeSourceSlice e := by
      change (hemisphereSourceEvaluation e n ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ RelativeHomotopyBoundary.edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hBase]
    exact RelativeHomotopyDeltaComparison.hemiSrcOverIso_comp_sourceEval e n
  have hTgtEval : eTgt.hom ≫ (targetOver e n).hom ≫ proj =
      simplicialOvercategoryRestrict (SSet.const (hemiTgtBase n))
        (const_edgeDiagram_eq e (hemiTgtBase n) (hemiTgtBase_proj n)) := by
    have hBase : (targetOver e n).hom ≫ proj =
        hemisphereTargetEvaluation e n ≫ RelativeHomotopyBoundary.edgeSourceSlice e := by
      change (hemisphereTargetEvaluation e n ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ RelativeHomotopyBoundary.edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hBase]
    exact RelativeHomotopyDeltaComparison.hemiTgtOverIso_comp_targetEval e n
  constructor
  · change (eSrc.hom ≫ (sourceOver e n).hom ≫ proj).app (op ⦋0⦌) cSrc = _
    rw [hSrcEval]; rfl
  · change (eTgt.hom ≫ (targetOver e n).hom ≫ proj).app (op ⦋0⦌) cTgt = _
    rw [hTgtEval]; rfl

private theorem rawBasePoint {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e) :
    (B.hemiTgt n).basePointHom (hemiTgtBase n) (hemiTgtBase_proj n) ≫
      (B.fibArrowToHemiTgtIso n).inv ≫ (B.fibJoinToArrowIso n).inv =
      (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
  have h1 : (B.hemiTgt n).basePointHom (hemiTgtBase n) (hemiTgtBase_proj n) ≫
      (B.fibArrowToHemiTgtIso n).inv =
      (B.fibArrow n).basePointHom (fibArrowBase n) (fibArrowBase_proj n) := by
    rw [Iso.comp_inv_eq]
    dsimp only [ArrowConeBundle.fibArrowToHemiTgtIso, asIso_hom, EdgeLimitCone.res,
      EdgeLimitCone.basePointHom]
    symm
    apply edgeConeBasePoint_comp_resMap
    · unfold hemiTgtToFibArrow
      exact arrowShapeMap_proj _ _ _
    · exact hemiTgtToFibArrow_base n
  have h2 : (B.fibArrow n).basePointHom (fibArrowBase n) (fibArrowBase_proj n) ≫
      (B.fibJoinToArrowIso n).inv =
      (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
    rw [Iso.comp_inv_eq]
    dsimp only [ArrowConeBundle.fibJoinToArrowIso, asIso_hom, EdgeLimitCone.res,
      EdgeLimitCone.basePointHom]
    symm
    apply edgeConeBasePoint_comp_resMap
    · exact fibArrowToJoin_proj n
    · exact fibArrowToJoin_base n
  rw [← Category.assoc, h1, h2]

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawTargetPoint {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e) {w : (boundarySlice e) _⦋0⦌}
    (k : targetOver e n ⟶ pointRepresentable w)
    (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id w))))
    (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) (rawTargetHemiVertex n e B)))) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    let y : (targetOver e n).left _⦋0⦌ := rawTargetHemiVertex n e B
    ∀ (hy : proj.app (op ⦋0⦌) ((targetOver e n).hom.app (op ⦋0⦌) y) = B.hemiTgtVertex n)
      (hk : (targetOver e n).hom.app (op ⦋0⦌) y =
        (pointRepresentable w).hom.app (op ⦋0⦌) (k.left.app (op ⦋0⦌) y)),
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀))
      (tHemi : HomotopyCategory.mk (B.hemiTgtVertex n) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) w)),
      homMapEq proj hy.symm rfl (homMapEq (pointRepresentable w).hom hk
        (pointProjection_vertex (Edge.id w)) (tk.uniqueUpToIso tv).hom) = tHemi.hom ∧
      eId.hom ≫ homMk ((representedEdge (targetPointFamily (a := a₀) e n ≫ k)).map proj) ≫ tHemi.inv =
        (B.hemiTgt n).basePointHom (hemiTgtBase n) (hemiTgtBase_proj n) := by
  intro proj a₀ y hy hk
  obtain ⟨eId, h⟩ := RelativeHomotopyDeltaComparison.targetPoint_compare_hemi e B n k tv tk
  refine ⟨eId, _, ?_, h⟩
  rw [homMapEq_rfl_right]
  rfl

end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
