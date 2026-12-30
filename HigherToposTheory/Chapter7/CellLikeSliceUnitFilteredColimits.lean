module

public import HigherToposTheory.Chapter7.CellLikeSelfIndexingUnit
public import HigherToposTheory.Chapter7.ProperFilteredColimits
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.PullbackSquaresOfColimits
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Filtered colimits of the actual slice unit

The native slice direct image is the ambient direct image on slices followed by
pullback along the original unit at the base object. Slice projection detects
colimits, and pullback preserves small colimits in an ∞-topos. Thus the
properness of the ambient morphism suffices for the native slice unit test on
small filtered colimits.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.CellLikeSliceShapeEquivalence HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperFilteredColimits HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.FilteredDiagonalBaseChange (PreservesColimitsOfShape)
open HigherToposTheory.SliceClassification HigherToposTheory.SliceAdjunction
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.CellLikeSelfIndexingUnit

noncomputable section

private theorem projection_eqToHom {Z : SSet.{u + 1}} {a b : (Δ[0] : SSet.{u + 1}) ⟶ Z}
    (h : a = b) : eqToHom (congrArg simplicialOvercategory h) ≫ simplicialOvercategoryProjection b =
      simplicialOvercategoryProjection a := by
  subst b
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem preservesColimitsOfShape_pullbackAlong {Y K : SSet.{u + 1}} [Y.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hY : IsInfinityTopos.{u, u + 1} Y) (e : (Δ[1] : SSet.{u + 1}) ⟶ Y)
    {r : ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ e) ⟶
      ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ e)}
    (hr : PullbackAlong e r) : PreservesColimitsOfShape K r := by
  intro c hc
  let W := simplicialRightCone K
  let T : W ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj Y := c ▷ Δ[1] ≫ hr.squares
  have hT : T ≫ arrowEndpoint Y 1 = snd W Δ[1] ≫ e := by
    simp only [T, W, Category.assoc, hr.over, whiskerRight_snd_assoc]
  have hCart (x : W _⦋0⦌) :
      IsCartesianEdge (arrowEndpoint Y 1) (IntervalCorrespondence.intervalEdge x ≫ T) := by
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ c ▷ (Δ[1] : SSet.{u + 1}) =
        IntervalCorrespondence.intervalEdge (c.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
        rfl
      · simp [IntervalCorrespondence.intervalEdge]
    dsimp only [T]
    rw [← Category.assoc, hEdge]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (hr.isLimit _)
  have hFace (i : Fin 2) : IntervalCorrespondence.intervalFace W i ≫ c ▷ (Δ[1] : SSet.{u + 1}) =
      c ≫ IntervalCorrespondence.intervalFace _ i := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  have h₁ : SSet.ι₁ ≫ T ≫ arrowEndpoint Y 0 = c ≫ fixedTargetSource _ := by
    change IntervalCorrespondence.intervalFace W 1 ≫ _ = _
    simp only [T, Category.assoc, reassoc_of% (hFace 1), reassoc_of% hr.target, fixedTargetSource]
  have h₀ : SSet.ι₀ ≫ T ≫ arrowEndpoint Y 0 = (c ≫ r) ≫ fixedTargetSource _ := by
    change IntervalCorrespondence.intervalFace W 0 ≫ _ = _
    simp only [T, Category.assoc, reassoc_of% (hFace 0), reassoc_of% hr.source, fixedTargetSource]
  have hColim (d : K ⟶ Y) : ∃ b, IsInfinityColimit d b := by
    obtain ⟨b, hb, hbCol⟩ := hY.admitsSmallColimits (K := K) d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨b, hb⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hTarget := (isColimitDiagram_iff_isColimitDiagram_comp_fixedTargetSource _ c hColim).1 hc
  exact (isColimitDiagram_iff_isColimitDiagram_comp_fixedTargetSource _ (c ≫ r) hColim).2
    (h₀ ▸ isColimitDiagram_source_of_pullbackFamily (hY.hasSmallUniversalColimits K)
      hColim T e hT hCart (h₁.symm ▸ hTarget))

set_option backward.isDefEq.respectTransparency false in
/-- If an ambient direct image preserves colimits of a small shape, then so does its
original native slice direct image. The comparison uses pullback along the actual unit
at the selected base object. -/
theorem preservesColimitsOfShape_slicePushforward_of_preserves {X Y K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    (hp : PreservesColimitsOfShape K p.pushforward) :
    PreservesColimitsOfShape K (sliceGeometricMorphism p U).pushforward := by
  let : X.Quasicategory := p.leftExact.2.1
  let : Y.Quasicategory := p.leftExact.1
  let (Z : SSet.{u + 1}) [Z.Quasicategory] (q : (Δ[0] : SSet.{u + 1}) ⟶ Z) :
      (simplicialOvercategory q).Quasicategory := quasicategory_simplicialOvercategory q
  let (Z : SSet.{u + 1}) [Z.Quasicategory] (q : (Δ[0] : SSet.{u + 1}) ⟶ Z) :
      (ArrowSlice q).Quasicategory := by
    let : InnerFibration (arrowEndpoint Z 1) := arrowTarget_innerFibration
    exact quasicategory_of_innerFibration (pullback.snd (arrowEndpoint Z 1) q)
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 p.adjunction
  obtain ⟨r, hr, B, hB, _, hR⟩ := exists_slicePushforward_pullback_unit p U η hη
  let c : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const U
  let a : (Δ[0] : SSet.{u + 1}) ⟶ X := SSet.const (p.inverseImage.app (op ⦋0⦌) U)
  let d := c ≫ p.inverseImage
  let e := unitEdge η c
  have ha : d = a := SSet.const_comp U p.inverseImage
  let J : simplicialOvercategory a ⟶ simplicialOvercategory d :=
    eqToHom (congrArg simplicialOvercategory ha.symm)
  let G : sliceOver (p.inverseImage.app (op ⦋0⦌) U) ⟶ simplicialOvercategory (d ≫ p.pushforward) :=
    J ≫ simplicialOvercategoryPostcomp d p.pushforward
  let e₁ := eqToHom (congrArg ArrowSlice (unitEdge_target η c).symm)
  let e₀ := eqToHom (congrArg ArrowSlice (unitEdge_source η c))
  have hG : G ≫ simplicialOvercategoryProjection (d ≫ p.pushforward) =
      simplicialOvercategoryProjection a ≫ p.pushforward := by
    dsimp only [G, J]
    rw [Category.assoc, simplicialOvercategoryPostcomp_projection, ← Category.assoc,
      projection_eqToHom ha.symm]
  intro t ht
  have htSrc := (isColimitDiagram_comp_simplicialOvercategoryProjection_iff
    p.sourceTopos.admitsSmallColimits a t).2 ht
  have htG : IsColimitDiagram (t ≫ G) := by
    apply (isColimitDiagram_comp_simplicialOvercategoryProjection_iff
      p.targetTopos.admitsSmallColimits (d ≫ p.pushforward) (t ≫ G)).1
    simpa only [Category.assoc, hG] using hp (t ≫ simplicialOvercategoryProjection a) htSrc
  have htG₁ : IsColimitDiagram ((t ≫ G) ≫ toArrowSlice (d ≫ p.pushforward)) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences_toArrowSlice _)
      (t ≫ G)).2 htG
  have htG₂ : IsColimitDiagram (((t ≫ G) ≫ toArrowSlice (d ≫ p.pushforward)) ≫ e₁) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso e₁)
      ((t ≫ G) ≫ toArrowSlice (d ≫ p.pushforward))).2 htG₁
  have htG₃ := preservesColimitsOfShape_pullbackAlong p.targetTopos e hr _ htG₂
  have htG₄ : IsColimitDiagram (((((t ≫ G) ≫ toArrowSlice (d ≫ p.pushforward)) ≫ e₁) ≫ r) ≫ e₀) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso e₀) _).2 htG₃
  have htGB : IsColimitDiagram ((t ≫ G) ≫ B) := by
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences_toArrowSlice c)
      ((t ≫ G) ≫ B)).1
    rw [Category.assoc]
    apply (isColimitDiagram_comp_iff_of_areHomotopic hB (t ≫ G)).2
    simpa only [Category.assoc] using htG₄
  have hR' : AreHomotopic (sliceGeometricMorphism p U).pushforward (G ≫ B) := hR
  exact (isColimitDiagram_comp_iff_of_areHomotopic hR' t).2 (Category.assoc t G B ▸ htGB)

/-- The direct image of the native slice morphism of a proper map preserves small filtered
colimits, with no pullback-square premise in `RTop`. -/
theorem preservesColimitsOfShape_slicePushforward_of_isProper {X Y K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p) (U : Y _⦋0⦌) (hK : IsKappaFiltered K Cardinal.aleph0.{u}) :
    PreservesColimitsOfShape K (sliceGeometricMorphism p U).pushforward :=
  preservesColimitsOfShape_slicePushforward_of_preserves p U
    (fun c hc ↦ (isKappaContinuousOfSize_of_isProperGeometricMorphism p hp).preserves_colimit hK c hc)

set_option maxHeartbeats 1000000 in
/-- The actual unit on the native slice is invertible at a small filtered colimit when
it is invertible on the vertices. The preserved cone is obtained from properness of the
original ambient morphism. -/
theorem isIso_sliceUnit_of_filtered_colimit_of_isProper {X Y K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p) (U : Y _⦋0⦌) (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    (c : simplicialRightCone K ⟶ sliceOver U) (hc : IsColimitDiagram c)
    (hvert : ∀ k : K _⦋0⦌, IsIso ((sliceUnitAdjunction p U).unit.app
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)))) :
    IsIso ((sliceUnitAdjunction p U).unit.app
      (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))) := by
  let pU := sliceGeometricMorphism p U
  have hleft : IsColimitDiagram (c ≫ pU.inverseImage) :=
    pU.adjunction.isColimitDiagram_comp c hc
  have hpres : IsColimitDiagram ((c ≫ pU.inverseImage) ≫ pU.pushforward) :=
    preservesColimitsOfShape_slicePushforward_of_isProper p hp U hK _ hleft
  exact isIso_unit_of_preserved_colimit pU (sliceUnitAdjunction p U) c hc
    (Category.assoc c pU.inverseImage pU.pushforward ▸ hpres) hvert

end

end HigherToposTheory.CellLikeSelfIndexingUnit
