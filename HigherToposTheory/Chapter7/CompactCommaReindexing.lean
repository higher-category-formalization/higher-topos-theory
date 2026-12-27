module

public import HigherToposTheory.Chapter7.CompactCommaFiniteColimits
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import HigherToposTheory.Chapter5.RightFibrationColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.PullbackSquaresOfColimits
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Finite colimits and reindexing of the compact comma

Finite colimits in each strict compact comma fiber are detected by the original
source map. A Cartesian cylinder in the compact comma evaluates to a family of
pullback squares. Universality of colimits in the ambient topos therefore
makes the associated reindexing functor preserve finite colimits.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local instance {Y : SSet.{u + 1}} [Y.Quasicategory] (U : Y _⦋0⦌) :
    (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory (SSet.const U)

private abbrev CompactFiber (Y : SSet.{u + 1}) [Y.Quasicategory] (F U : Y _⦋0⦌) :=
  pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)

private abbrev chartFiber {Y : SSet.{u + 1}} [Y.Quasicategory] (F U : Y _⦋0⦌) :=
  pullback ((compactSliceSubcategory U).ι ≫ sliceProj U) (sliceProj F)

private abbrev chartSource {Y : SSet.{u + 1}} [Y.Quasicategory] (F U : Y _⦋0⦌) :
    chartFiber F U ⟶ Y := pullback.snd _ _ ≫ sliceProj F

private abbrev fiberSource {Y : SSet.{u + 1}} [Y.Quasicategory] (F U : Y _⦋0⦌) :
    CompactFiber Y F U ⟶ Y := pullback.fst _ _ ≫ compactArrowPointCommaSource Y F

private theorem chartFiber_rightFibration {Y : SSet.{u + 1}} [Y.Quasicategory] (F U : Y _⦋0⦌) :
    IsRightFibration (pullback.fst ((compactSliceSubcategory U).ι ≫ sliceProj U) (sliceProj F)) :=
  (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection (SSet.const F))))

private theorem chartSource_cone {Y K : SSet.{u + 1}} [Y.Quasicategory] {F U : Y _⦋0⦌}
    (c : simplicialRightCone K ⟶ chartFiber F U) :
    c ≫ chartSource F U = c ≫ pullback.fst _ _ ≫ (compactSliceSubcategory U).ι ≫ sliceProj U := by
  congr 1
  exact pullback.condition.symm

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_compactChart_iff_source {Y K : SSet.{u + 1}} [Y.Quasicategory]
    [K.Finite] (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌)
    (c : simplicialRightCone K ⟶ chartFiber F U) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ chartSource F U) := by
  let V := compactSliceSubcategory U
  let v := V.ι ≫ sliceProj U
  let q := sliceProj F
  let P : ObjectProperty (sliceOver U).HomotopyCategory :=
    fun x ↦ IsEtaleLocallyConstantCompact (HomotopyCategory.objEquiv x)
  let : FunctorToTypes.Small.{u} K := small_of_finite.{u, u + 1} K inferInstance
  let : V.toSSet.Quasicategory := fullSubcategory_quasicategory P
  let : InnerFibration q := (isRightFibration_simplicialOvercategoryProjection _).innerFibration
  let : InnerFibration (pullback.fst v q) := (chartFiber_rightFibration F U).innerFibration
  let : (chartFiber F U).Quasicategory := quasicategory_of_innerFibration (pullback.fst v q)
  constructor
  · intro hc
    let d := simplicialRightConeDiagram.app K ≫ c
    let hU := isInfinityTopos_simplicialOvercategory hY U
    obtain ⟨b, hb, hbCol⟩ := hU.admitsSmallColimits (K := K) (d ≫ pullback.fst v q ≫ V.ι)
    have hMem := hbCol.isEtaleLocallyConstantCompact_finite hU fun k ↦ by
      rw [hb, ← Category.assoc]
      exact (mem_fullSubcategory_obj_zero P _).1 ((d ≫ pullback.fst v q).app (op ⦋0⦌) k).property
    have hbApex : IsEtaleLocallyConstantCompact (b.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
      change IsEtaleLocallyConstantCompact (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ b)) at hMem
      rwa [SSet.yonedaEquiv_comp] at hMem
    obtain ⟨l, hl, hlC, hlCol⟩ := exists_compactCommaChartColimit_of_mem_apex (K := K) hY U F d b hb hbCol hbApex
    have hSrc : l ≫ chartSource F U = b ≫ sliceProj U := by
      rw [chartSource_cone, reassoc_of% hlC]
    have h := (isColimitDiagram_iff_of_areHomotopic
      ((areHomotopic_of_isColimitDiagram_same_base hlCol hc hl).comp_right (chartSource F U))).1
    exact h (hSrc.symm ▸ preservesSmallColimits_simplicialOvercategoryProjection
      hY.admitsSmallColimits (SSet.const U) b hbCol)
  · intro hc
    have h₁ : IsColimitDiagram (c ≫ pullback.fst v q) := by
      apply isColimitDiagram_of_fullSubcategory P
      apply (isColimitDiagram_comp_simplicialOvercategoryProjection_iff hY.admitsSmallColimits
        (SSet.const U) _).1
      change IsColimitDiagram (((c ≫ pullback.fst v q) ≫ V.ι) ≫ sliceProj U)
      rwa [Category.assoc, Category.assoc, ← chartSource_cone c]
    have h₂ : IsColimitDiagram (c ≫ pullback.snd v q) :=
      (isColimitDiagram_comp_simplicialOvercategoryProjection_iff hY.admitsSmallColimits
        (SSet.const F) _).1 (by simpa only [Category.assoc] using hc)
    have h₂rel : IsRelativeColimitDiagram q (c ≫ pullback.snd v q) :=
      (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (by simpa only [Category.assoc] using hc)).2 h₂
    exact (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp h₁).1
      (isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback v q).flip c h₂rel)

/-- A finite cone in the strict compact comma fiber is colimiting exactly when its original
source cone in the ambient topos is colimiting. -/
theorem isColimitDiagram_compactCommaFiber_iff_source {Y K : SSet.{u + 1}} [Y.Quasicategory]
    [K.Finite] (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌)
    (c : simplicialRightCone K ⟶ pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)) :
    IsColimitDiagram c ↔ IsColimitDiagram
      (c ≫ pullback.fst _ _ ≫ compactArrowPointCommaSource Y F) := by
  let : (compactSliceSubcategory U).toSSet.Quasicategory := fullSubcategory_quasicategory _
  let : InnerFibration (pullback.fst ((compactSliceSubcategory U).ι ≫ sliceProj U) (sliceProj F)) :=
    (chartFiber_rightFibration F U).innerFibration
  let : (chartFiber F U).Quasicategory := quasicategory_of_innerFibration (pullback.fst _ _)
  let : InnerFibration (compactArrowPointCommaBase Y F) :=
    (isCartesianFibration_compactArrowPointCommaBase hY F).innerFibration
  let : (CompactFiber Y F U).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨m, hm, heq⟩ := categoricalEquivalences_compactFiberChartComparison_over_fixedTarget hY F U
  obtain ⟨g, _, hgm⟩ := (categoricalEquivalences_iff_exists_inverse m).1 hm
  have hgm' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgm
  have h : AreHomotopic ((c ≫ g) ≫ m) c := by
    simpa only [Category.assoc, Category.comp_id] using hgm'.comp_left c
  have hs : m ≫ fiberSource F U = chartSource F U := by
    change m ≫ pullback.fst _ _ ≫ compactArrowPointCommaSlice Y F ≫ sliceProj F = _
    simpa only [Category.assoc] using congrArg (· ≫ sliceProj F) heq
  have hSrc : AreHomotopic ((c ≫ g) ≫ chartSource F U) (c ≫ fiberSource F U) := by
    rw [← hs, ← Category.assoc]
    exact h.comp_right _
  change IsColimitDiagram c ↔ IsColimitDiagram (c ≫ fiberSource F U)
  exact (isColimitDiagram_iff_of_areHomotopic h).symm.trans
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences hm (c ≫ g)).trans
      ((isColimitDiagram_compactChart_iff_source hY F U (c ≫ g)).trans
        (isColimitDiagram_iff_of_areHomotopic hSrc)))

private theorem originalFiberInclusion {Y : SSet.{u + 1}} [Y.Quasicategory]
    (F : Y _⦋0⦌) (e : (Δ[1] : SSet.{u + 1}) ⟶ Y) (i : Fin 2) :
    (SimplicialCorrespondence.edgeEndpointFiberIso (compactArrowPointCommaBase Y F) e i).inv ≫
      pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The actual Cartesian functor between strict compact comma fibers associated to an edge
preserves finite colimits. The proof evaluates its associated cylinder in the original arrow
category and uses universality of colimits for the resulting family of pullback squares. -/
theorem preservesFiniteColimits_compactCommaFiber_reindexing {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) (e : (Δ[1] : SSet.{u + 1}) ⟶ Y)
    (g : pullback (compactArrowPointCommaBase Y F) (edgeEndpointPoint e 1) ⟶
      pullback (compactArrowPointCommaBase Y F) (edgeEndpointPoint e 0))
    (hg : (IntervalCorrespondence.ofEdge (compactArrowPointCommaBase Y F) e).IsAssociatedRight g) :
    PreservesFiniteColimits g := by
  intro K hK c hc
  let p := compactArrowPointCommaBase Y F
  let E := compactArrowPointCommaEval Y F
  let W := simplicialJoin K (Δ[0] : SSet.{u + 1})
  let u₀ := e.app _ (stdSimplex.obj₀Equiv.symm 0)
  let u₁ := e.app _ (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨G, hG⟩ := hg
  let T : W ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj Y :=
    c ▷ Δ[1] ≫ G.hom ≫ pullback.fst p e ≫ E
  have hEnd₀ : E ≫ arrowEndpoint Y 0 = compactArrowPointCommaSource Y F :=
    indexedArrowPointCommaEval_arrowEndpoint_zero _ _
  have hEnd₁ : E ≫ arrowEndpoint Y 1 = p := indexedArrowPointCommaEval_arrowEndpoint_one _ _
  have hGOver : G.hom ≫ pullback.snd p e = snd _ Δ[1] := G.over
  have hProj : T ≫ arrowEndpoint Y 1 = snd W Δ[1] ≫ e := by
    simp only [T, Category.assoc, hEnd₁]
    rw [pullback.condition, ← Category.assoc G.hom, hGOver, whiskerRight_snd_assoc]
  have hCart : ∀ x : W _⦋0⦌,
      IsCartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ T) := by
    intro x
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ c ▷ (Δ[1] : SSet.{u + 1}) =
        IntervalCorrespondence.intervalEdge (c.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
        rfl
      · simp [IntervalCorrespondence.intervalEdge]
    have hBase : IsCartesianEdge p
        ((IntervalCorrespondence.intervalEdge (c.app (op ⦋0⦌) x) ≫ G.hom) ≫ pullback.fst p e) :=
      ((isCartesianFibration_compactArrowPointCommaBase hY F).isCartesianEdge_iff_of_isPullback
        (IsPullback.of_hasPullback p e) _).1 (hG _)
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    simp only [T, ← Category.assoc, hEdge]
    exact isPullbackSquare_compactArrowPointCommaEval_of_isCartesianEdge hY F hBase
  have hFace (i : Fin 2) : IntervalCorrespondence.intervalFace W i ≫ c ▷ (Δ[1] : SSet.{u + 1}) =
      c ≫ IntervalCorrespondence.intervalFace _ i := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  have h₁ : SSet.ι₁ ≫ T ≫ arrowEndpoint Y 0 = c ≫ fiberSource F u₁ := by
    change IntervalCorrespondence.intervalFace W 1 ≫ _ = _
    simp only [T, Category.assoc, reassoc_of% (hFace 1), reassoc_of% G.atTarget, hEnd₀]
    change c ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫
      pullback.fst _ _ ≫ pullback.fst p e ≫ compactArrowPointCommaSource Y F = _
    rw [reassoc_of% (originalFiberInclusion F e 1)]
  have h₀ : SSet.ι₀ ≫ T ≫ arrowEndpoint Y 0 = (c ≫ g) ≫ fiberSource F u₀ := by
    change IntervalCorrespondence.intervalFace W 0 ≫ _ = _
    simp only [T, Category.assoc, reassoc_of% (hFace 0), reassoc_of% G.atSource, hEnd₀]
    change c ≫ g ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
      pullback.fst _ _ ≫ pullback.fst p e ≫ compactArrowPointCommaSource Y F = _
    rw [reassoc_of% (originalFiberInclusion F e 0)]
  let : FunctorToTypes.Small.{u} K := small_of_finite.{u, u + 1} K hK
  have hColim (d : K ⟶ Y) : ∃ b, IsInfinityColimit d b := by
    obtain ⟨b, hb, hbCol⟩ := hY.admitsSmallColimits (K := K) d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨b, hb⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hc₁ := (isColimitDiagram_compactCommaFiber_iff_source hY F u₁ c).1 hc
  have h := isColimitDiagram_source_of_pullbackFamily (hY.hasSmallUniversalColimits K)
    hColim T e hProj hCart (h₁.symm ▸ hc₁)
  exact (isColimitDiagram_compactCommaFiber_iff_source hY F u₀ (c ≫ g)).2 (h₀ ▸ h)

end

end HigherToposTheory
