module

public import HigherToposTheory.Chapter7.CompactArrowClassifier
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter5.BicartesianClassificationDuality
public import HigherToposTheory.Chapter4.FiberwiseColimitExtensions
public import HigherToposTheory.Chapter5.FilteredSpaceColimits

import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import all HigherToposTheory.Chapter6.ArrowClassLocalityCatClassifier
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks

/-!
# Compact comma indices over a site

The compact arrow classifier bounds the indexing slice over each base
object. The compact comma over that object adds the original map to the
fixed target by a right fibration with small fibers.

On the opposite site the resulting index admits a coCartesian model
whose pushforwards recover Cartesian pullback. Relative colimit cones on
this model preserve the original pointed total space by pullback.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification
open HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The strict fiber of the original fixed-target compact comma is an
essentially small ∞-category. -/
theorem isEssentiallySmallQuasicategory_compactArrowPointCommaFiber
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F U : Y _⦋0⦌) : IsEssentiallySmallQuasicategory.{u}
      (pullback (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U)) := by
  let L := etaleLocallyConstantCompactArrows Y
  let b := SSet.const (X := Δ[0]) U
  let R := arrowClassFixedTargetSlice L b
  let d := R.ι ≫ pullback.fst (arrowEndpoint Y 1) b ≫ arrowEndpoint Y 0
  let s := sliceProj F
  let q := pullback.fst d s
  have hLoc := InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos hY
  have hL := isPullbackStableArrowClass_etaleLocallyConstantCompactArrows hY
  have hCart := EtaleSliceFibration.isCartesianFibration_targetEval hY
  let : InnerFibration (arrowEndpoint Y 1) := hCart.innerFibration
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : (fixedTargetArrowFiber b).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : R.toSSet.Quasicategory := by
    change (arrowClassFixedTargetSlice L b : SSet.{u + 1}).Quasicategory
    rw [arrowClassFixedTargetSlice_eq_fullSubcategory]
    exact fullSubcategory_quasicategory _
  obtain ⟨B, hB⟩ := exists_classifyingObject_etaleLocallyConstantCompactArrows hY
  have hR : IsEssentiallySmallQuasicategory.{u} R.toSSet :=
    (essentiallySmall_arrowClassFixedTargetSlice_iff_pullbackFiber hLoc hL hCart U).2
      (hB.essentiallySmall_arrowClassPullbackFiber hLoc hL hCart U)
  have hs : IsRightFibration s := isRightFibration_simplicialOvercategoryProjection (SSet.const F)
  have hq : IsRightFibration q :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback d s).flip
        ((isRightFibration_iff_rightFibrations _).1 hs))
  have hP : IsEssentiallySmallQuasicategory.{u} (pullback d s) := by
    apply isEssentiallySmallQuasicategory_of_rightFibration hq hR
    intro x
    let a : (Δ[0] : SSet.{u + 1}) ⟶ R.toSSet := SSet.const x
    have hpb := ((IsPullback.of_hasPullback q a).flip.paste_vert (IsPullback.of_hasPullback d s)).flip
    rw [show a ≫ d = SSet.const (d.app (op ⦋0⦌) x) from SSet.const_comp x d] at hpb
    obtain ⟨K, hKs, hKq, f, hf⟩ := isEssentiallySmallSpace_simplicialOvercategoryFiber hLoc
      (SSet.const (X := Δ[0]) F) (d.app (op ⦋0⦌) x)
    exact ⟨K, hKs, hKq, f ≫ hpb.isoPullback.inv,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hf (simplicialGeometricWeakEquivalences.of_isIso _)⟩
  let e : pullback (compactArrowPointCommaBase Y F) b ≅ pullback d s := indexedArrowPointCommaFiberIso L F U
  obtain ⟨K, hKs, hKq, f, hf⟩ := hP
  exact ⟨K, hKs, hKq, f ≫ e.inv, categoricalEquivalences.comp_mem _ _ hf (categoricalEquivalences.of_isIso _)⟩

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pull the fixed-target compact comma back to the supplied site. It has a
classified coCartesian realization on the opposite site. Its pushforward
functors agree, up to equivalence of functors, with the original Cartesian
restrictions at every site edge. -/
theorem exists_compactArrowPointComma_oppositeSiteIndex
    {Y S : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (i : S ⟶ Y) :
    let p := pullback.snd (compactArrowPointCommaBase Y F) i
    ∃ (χ : S.op ⟶ catInfinity.{u}) (J : SSet.{u + 1}) (q : J ⟶ S.op),
      ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ) ∧
      ClassifiesLargeCocartesianFibration q χ ∧
      ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S)
        {r : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
        {l : pullback q (edgeEndpointPoint (opEdgeMap e) 0) ⟶ pullback q (edgeEndpointPoint (opEdgeMap e) 1)},
        (IntervalCorrespondence.ofEdge p e).IsAssociatedRight r →
        (IntervalCorrespondence.ofEdge q (opEdgeMap e)).IsAssociatedLeft l →
        AreEquivalentFunctors r l := by
  intro p
  let p₀ := compactArrowPointCommaBase Y F
  have hp : IsCartesianFibration p :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p₀ i)
      (isCartesianFibration_compactArrowPointCommaBase hY F)
  have hSmall (s : (Δ[0] : SSet.{u + 1}) ⟶ S) : IsEssentiallySmallQuasicategory.{u} (pullback p s) := by
    have h := isEssentiallySmallQuasicategory_compactArrowPointCommaFiber hY F (SSet.yonedaEquiv (s ≫ i))
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply] at h
    obtain ⟨K, hKs, hKq, f, hf⟩ := h
    let e := pullbackLeftPullbackSndIso p₀ i s
    exact ⟨K, hKs, hKq, f ≫ e.inv, categoricalEquivalences.comp_mem _ _ hf (categoricalEquivalences.of_isIso _)⟩
  obtain ⟨ψ, hψ⟩ := (exists_classifiesLargeCartesianFibration_iff hp).2 hSmall
  let χ := oppositeCatClassifier (ψ ≫ catInfinity.oppositeIso.inv)
  have hEq : oppositeOfClassifier χ = ψ := by
    have hOpp : oppositeOfClassifier χ = catClassifierOfOpposite χ ≫ catInfinity.oppositeIso.hom := by
      simp only [oppositeOfClassifier, catClassifierOfOpposite, Category.assoc]
      rfl
    rw [hOpp]
    change catClassifierOfOpposite (oppositeCatClassifier (ψ ≫ catInfinity.oppositeIso.inv)) ≫
      catInfinity.oppositeIso.hom = ψ
    rw [catClassifierOfOpposite_oppositeCatClassifier, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hχ : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ) := hEq.symm ▸ hψ
  obtain ⟨J, q, hq⟩ := exists_large_classifiesCocartesianFibration χ
  refine ⟨χ, J, q, hχ, hq, fun e r l hr hl ↦ ?_⟩
  obtain ⟨A, B, f, hf⟩ : ∃ (A B : SmallQuasicategory.{u}) (f : A.1 ⟶ B.1),
      opEdgeMap e ≫ χ = catInfinityEdgeOf f := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq.1 |>.1
  let (j : Fin 2) : (pullback p (edgeEndpointPoint e j)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  let (j : Fin 2) : (pullback q (edgeEndpointPoint (opEdgeMap e) j)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q _)
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A.1).Quasicategory := (quasicategory_ulift_iff _).2 A.2
  let : ((SSet.uliftFunctor.{u + 1, u}).obj B.1).Quasicategory := (quasicategory_ulift_iff _).2 B.2
  exact AreEquivalentFunctors.of_cospan (hχ.areEquivalentFunctors_edge e hr hf)
    (hq.areEquivalentFunctors_edge (opEdgeMap e) hl hf)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The existing relative colimit construction applies to a varying small
index and its actual parametrized space diagram. Its chosen extension
retains the original pointed total by a pullback along the relative cone
inclusion. -/
theorem exists_pointedTotal_fiberwiseColimitExtension_of_essentiallySmallFibers
    {S J D E : SSet.{u + 1}} (q : J ⟶ S) (hq : IsCocartesianFibration q)
    (hsmall : ∀ s : S _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
      (pullback q (SSet.const (X := Δ[0]) s)))
    (b : J ⟶ functorSimplicialSet D spaces.{u}) (p : E ⟶ D ⊗ J)
    {g : E ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    (h : IsPullback g p pointedSpacesProjection (uncurry b)) :
    let W := functorSimplicialSet D spaces.{u}
    let K := Over.mk q
    let d : K ⟶ Over.mk (snd W S) := Over.homMk (lift b q) (lift_snd _ _)
    let Z := Over.mk (𝟙 S)
    ∃ c : FiberwiseColimitExtensions d Z,
      let c₀ := c.val.val.left ≫ fst W S
      ∃ a : E ⟶ pullback pointedSpacesProjection (uncurry c₀),
        a ≫ pullback.fst pointedSpacesProjection (uncurry c₀) = g ∧
        IsPullback a p (pullback.snd pointedSpacesProjection (uncurry c₀))
          (D ◁ (RelativeFatJoin.inlOver K Z).left) := by
  intro W K d Z
  let : W.Quasicategory := functorSimplicialSet_quasicategory D spaces.{u}
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq |>.1
  let t := snd W S
  have hProduct := product_isPullback_terminal W S
  have ht : IsCartesianFibration t :=
    isCartesianFibration_of_isPullback hProduct (MarkedSSet.isCartesianFibration_toPoint W)
  let : InnerFibration t := ht.innerFibration
  have hColim (s : S _⦋0⦌) : ∃ c : (simplicialUndercategory (vertexDiagram d s)) _⦋0⦌,
      IsInfinityColimit (vertexDiagram d s) c := by
    let v : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const s
    let M := pullback q v
    let T := pullback t v
    let : T.Quasicategory := quasicategory_of_innerFibration (pullback.snd t v)
    have hFiber := (IsPullback.of_hasPullback t v).paste_horiz hProduct
    rw [show v ≫ stdSimplex.isTerminalObj₀.from S = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _] at hFiber
    let : IsIso (pullback.fst t v ≫ fst W S) := hFiber.isIso_fst_of_isIso
    let e : T ≅ W := asIso (pullback.fst t v ≫ fst W S)
    obtain ⟨A, hAs, hAq, k, hk⟩ := hsmall s
    let : FunctorToTypes.Small.{u} A := hAs
    have hW (f : M ⟶ W) : ∃ c : simplicialRightCone M ⟶ W,
        simplicialRightConeDiagram.app M ≫ c = f ∧ IsColimitDiagram c := by
      obtain ⟨c, hc₁, hc₂⟩ := exists_colimitDiagram_functorSimplicialSet (k ≫ f)
        (fun x ↦ exists_colimitDiagram_spaces _)
      exact exists_colimitDiagram_of_cofinal_restriction
        (isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences _ hk)) f hc₁ hc₂
    obtain ⟨c, hc₁, hc₂⟩ := exists_colimitDiagram_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) hW (vertexDiagram d s)
    let x := (simplicialUndercategoryVertexEquiv (vertexDiagram d s)).symm ⟨c, hc₁⟩
    exact ⟨x, (isInfinityColimit_iff_isColimitDiagram _ x).2 (by simpa only [x, Equiv.apply_symm_apply] using hc₂)⟩
  obtain ⟨⟨c⟩, _, _⟩ := exists_fiberwiseColimitExtension (p := d) hq ht hColim
  let c₀ := c.val.val.left ≫ fst W S
  let k := (RelativeFatJoin.inlOver K Z).left
  have hk : k ≫ c₀ = b := by
    have h' : k ≫ c.val.val.left = lift b q := congrArg Over.Hom.left c.val.property
    change k ≫ (c.val.val.left ≫ fst W S) = b
    rw [← Category.assoc, h', lift_fst]
  have hb : (D ◁ k) ≫ uncurry c₀ = uncurry b := by rw [← uncurry_natural_left, hk]
  let a := pullback.lift g (p ≫ (D ◁ k)) (by rw [Category.assoc, hb]; exact h.w)
  have ha : a ≫ pullback.fst pointedSpacesProjection (uncurry c₀) = g := pullback.lift_fst _ _ _
  have hOuter : IsPullback (a ≫ pullback.fst pointedSpacesProjection (uncurry c₀)) p
      pointedSpacesProjection ((D ◁ k) ≫ uncurry c₀) := by
    rw [ha, hb]
    exact h
  exact ⟨c, a, ha, IsPullback.of_right hOuter (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback pointedSpacesProjection (uncurry c₀))⟩

end HigherToposTheory
