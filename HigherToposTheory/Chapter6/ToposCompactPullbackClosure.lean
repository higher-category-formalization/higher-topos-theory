module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter6.SmallUniversalColimits

import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.AccessibleCompactRanks
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter5.AdjointKappaContinuity
import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.CompactPresheaves
import all HigherToposTheory.Chapter5.CompactPushouts
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PresentableUndercategories
import HigherToposTheory.Chapter5.SaturatedClassExamples
import all HigherToposTheory.Chapter5.SaturatedCodiagonals
import HigherToposTheory.Chapter5.SaturatedFactorizationSystems
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories
import HigherToposTheory.Chapter5.StronglySaturatedClasses
import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Pullback closure of `τ`-compact objects in an ∞-topos at all sufficiently large regular ranks

Let `X : SSet.{u + 1}` be an ∞-topos (`IsInfinityTopos.{u, u + 1} X`). This module proves that
there exists a cardinal threshold `κ₀ : Cardinal.{u}` such that for **every** regular cardinal
`τ ≥ κ₀` (with no sharpness hypothesis `HasSharpCardinalBound`), the full subcategory of
`τ`-compact objects of `X` is closed under pullbacks:

* `IsInfinityTopos.exists_pullbackClosedCompactObjects_threshold`

## Proof overview

1. Present `X` as an accessible left exact localization `L : 𝒫(C) ⇄ X : R` of presheaves on a
   small quasicategory `C : SSet.{u}` (`exists_printedPresheaf_presentation`), with `R` fully
   faithful and `κ_cont`-continuous and `essImage R = localObjects S₀` for a `u`-small set `S₀`
   of arrows in `𝒫(C)`.
2. Choose one regular cardinal `λ > ℵ₀` above `κ_cont`, above the size of an `ℵ₀`-compact
   generator of `𝒫(C)`, and above the compactness ranks of all endpoints of `S₀` and of all
   iterated codiagonals of `S₀` (`SaturatedCodiagonals.exists_codiagonals`).
3. For any regular cardinal `τ ≥ λ` and any `τ`-compact presheaf `F ∈ 𝒫(C)^τ`, consider the full
   subcategory `𝒟 ⊆ 𝒫(C)_{F/}` spanned by arrows `F ⟶ F̃` in `stronglySaturatedClosure S₀` that
   are `λ`-compact in `𝒫(C)_{F/}` and have `F̃ ∈ 𝒫(C)^τ`. Then `𝒟` is essentially `u`-small,
   closed under `λ`-small colimits in `𝒫(C)_{F/}` (hence `λ`-filtered), and closed under pushouts
   along the codiagonal arrows of `S₀` (since coproducts `F ⟶ F ⊔ a` with `a ∈ 𝒫(C)^λ` are
   `λ`-compact in `𝒫(C)_{F/}`). Its colimit `F ⟶ E` is therefore an `L`-equivalence to an
   `S₀`-local object `E ≃ R(L(F))`, expressing `R(L(F))` as a `λ`-filtered colimit of `τ`-compact
   presheaves `F̃` with `L(F) ≃ L(F̃)`.
4. Consequently, every cospan `L(y(c₁)) ⟶ L(F) ⟵ L(y(c₂))` in `X` lifts to a cospan
   `y(c₁) ⟶ F̃ ⟵ y(c₂)` in `𝒫(C)^τ` with `L(F̃) ≃ L(F)`. Since `𝒫(C)` is `ℵ₀`-accessible and
   `ℵ₀ ≪ τ` holds for every uncountable regular `τ`, `𝒫(C)^τ` is closed under pullbacks (HTT
   Proposition 5.4.7.4), and `L` preserves both pullbacks (left exactness) and `τ`-compact
   objects (HTT Proposition 5.5.7.2). Hence `L(y(c₁)) ×_{L(F)} L(y(c₂))` is `τ`-compact in `X`.
5. Every `τ`-compact object of `X` is a retract of `L(F)` for a `τ`-small colimit `F` of
   representables (via `SmallSubcomplex`). Retract stability and universality of small colimits
   in `X` then reduce an arbitrary pullback `A ×_Z B` of `τ`-compact objects in `X` to the
   representable case `L(y(c₁)) ×_{L(F)} L(y(c₂))`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
  IsWeaklyContractible
open HigherToposTheory.LocalEquivalences (undercategoryEdge undercategoryOfEdges
  mem_undercategoryOfEdges_vertex)
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace ToposCompactPullbackClosure

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Compactness of coproducts `(F → F ⊔ a)` and pushouts in `𝒫(C)_{F/}` -/

private theorem trivialKanFibrations_isGeometricWeakEquivalence {X Y : SSet.{u + 1}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : simplicialGeometricWeakEquivalences f := by
  have hrlp : (monomorphisms SSet.{u + 1}).rlp f := by rwa [SSet.rlp_monomorphisms]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms f hrlp)

/-- If `e : E ⟶ F` is a trivial Kan fibration over `B`, then pulling back a map `i : K ⟶ B`
along `E ⟶ B` is a geometric weak equivalence iff pulling it back along `F ⟶ B` is. -/
private theorem geometric_pullback_fst_iff_of_trivialKanFibration_over
    {E F B K : SSet.{u + 1}} {pE : E ⟶ B} {pF : F ⟶ B} {e : E ⟶ F}
    (he : trivialKanFibrations e) (hcomm : e ≫ pF = pE) (i : K ⟶ B) :
    simplicialGeometricWeakEquivalences (pullback.fst pE i) ↔
      simplicialGeometricWeakEquivalences (pullback.fst pF i) := by
  let : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let eK : pullback pE i ⟶ pullback pF i :=
    pullback.lift (pullback.fst pE i ≫ e) (pullback.snd pE i) (by
      rw [Category.assoc, hcomm, pullback.condition])
  have hsq : eK ≫ pullback.fst pF i = pullback.fst pE i ≫ e := pullback.lift_fst _ _ _
  have hpb : IsPullback (pullback.fst pE i) eK e (pullback.fst pF i) :=
    IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq.symm) fun s ↦
      ⟨pullback.lift s.fst (s.snd ≫ pullback.snd pF i) (by
          rw [← hcomm, ← Category.assoc, s.condition, Category.assoc, pullback.condition,
            Category.assoc]),
        pullback.lift_fst _ _ _,
        pullback.hom_ext
          (by simp only [PullbackCone.mk_snd, Category.assoc, hsq, pullback.lift_fst_assoc, s.condition])
          (by simp only [PullbackCone.mk_snd, Category.assoc, eK, pullback.lift_snd]),
        fun {m} hm₁ hm₂ ↦ by
          let m' : s.pt ⟶ pullback pE i := m
          change m' = pullback.lift s.fst (s.snd ≫ pullback.snd pF i) _
          apply pullback.hom_ext
          · exact hm₁.trans (pullback.lift_fst _ _ _).symm
          · have h := congrArg (· ≫ pullback.snd pF i) hm₂
            simp only [PullbackCone.mk_snd, Category.assoc, eK, pullback.lift_snd] at h
            exact h.trans (pullback.lift_snd _ _ _).symm⟩)
  have heK : trivialKanFibrations eK := trivialKanFibrations.of_isPullback hpb he
  have hwE : W e := trivialKanFibrations_isGeometricWeakEquivalence he
  have hwEK : W eK := trivialKanFibrations_isGeometricWeakEquivalence heK
  constructor
  · intro h
    have h1 : W (eK ≫ pullback.fst pF i) := by rw [hsq]; exact W.comp_mem _ _ h hwE
    exact W.of_precomp _ _ hwEK h1
  · intro h
    have h1 : W (pullback.fst pE i ≫ e) := by rw [← hsq]; exact W.comp_mem _ _ hwEK h
    exact W.of_postcomp _ _ hwE h1

/-- `IsPushout` for `(Δ[0] ⨿ Δ[0]) ⋆ Z` from `Z ⟶ Δ[0] ⋆ Z`. -/
private theorem isPushout_coprod_simplicialJoin_right (Z : SSet.{u + 1}) :
    IsPushout
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Z)
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Z)
      (simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Z))
      (simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Z)) := by
  let J := simplicialJoinFixedRight Z
  let : PreservesColimitsOfShape WalkingSpan J :=
    simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan Z
  have hBase : IsPushout
      (initial.to (Δ[0] : SSet.{u + 1})) (initial.to (Δ[0] : SSet.{u + 1}))
      (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) coprod.inr :=
    IsPushout.of_isColimit (PushoutCocone.isColimitAux'
      (PushoutCocone.mk (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) coprod.inr
        (initial.hom_ext _ _)) fun s ↦
      ⟨coprod.desc s.inl s.inr, coprod.inl_desc _ _, coprod.inr_desc _ _,
        fun hm₁ hm₂ ↦ coprod.hom_ext
          (hm₁.trans (coprod.inl_desc _ _).symm) (hm₂.trans (coprod.inr_desc _ _).symm)⟩)
  have hMap := hBase.map J
  let eInit : simplicialJoin (⊥_ SSet.{u + 1}) Z ≅ Z :=
    (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u + 1})) Z).symm
  have hInr : eInit.inv ≫ J.map (initial.to (Δ[0] : SSet.{u + 1})) =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Z := by
    change simplicialJoinInr (⊥_ SSet.{u + 1}) Z ≫
      simplicialJoinBifunctor.map (initial.to (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 Z) = _
    rw [simplicialJoinInr_naturality, Category.id_comp]
  exact hMap.of_iso eInit (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq, hInr])
    (by rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq, hInr])
    (by simp [J, simplicialJoinFixedRight]) (by simp [J, simplicialJoinFixedRight])

/-- The inclusion `Δ[0] ⋆ Δ[0] ⟶ (Δ[0] ⨿ Δ[0]) ⋆ Δ[0]` on the first summand is right anodyne,
being a pushout of `simplicialJoinInr Δ[0] Δ[0] : Δ[0] ⟶ Δ[0] ⋆ Δ[0]`. -/
private theorem isRightAnodyne_coprod_inl_join :
    IsRightAnodyne (simplicialJoinBifunctor.map
      ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) := by
  have hInr : IsRightAnodyne (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]) := by
    have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    have hRA := isRightAnodyne_const_stdSimplex_last.{u + 1} 1
    rw [← hδ] at hRA
    have hEq : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] =
        stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv := by
      apply (Iso.eq_comp_inv _).2
      rw [simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    rw [hEq]
    intro X Y p hp
    let : HasLiftingProperty (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) p :=
      hRA p hp
    infer_instance
  intro X Y p hp
  have : HasLiftingProperty (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]) p := hInr p hp
  let po := isPushout_coprod_simplicialJoin_right.{u} Δ[0]
  constructor
  intro u v sq
  have sq' : CommSq (simplicialJoinInr Δ[0] Δ[0] ≫ u)
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]) p
      (simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ v) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, po.w, Category.assoc]⟩
  refine ⟨⟨⟨po.desc u sq'.lift sq'.fac_left.symm, po.inl_desc _ _ _, ?_⟩⟩⟩
  apply po.hom_ext
  · rw [po.inl_desc_assoc, sq.w]
  · rw [po.inr_desc_assoc, sq'.fac_right]

/-- The undercategory of a binary coproduct diagram `coprod.desc (const F) (const a)` is
canonically isomorphic to the pullback `P_{F/} ×_P P_{a/}` over `P_{F/}`. -/
private def undercategoryCoprodPullbackIso {P : SSet.{u + 1}} (F a : P _⦋0⦌) :
    simplicialUndercategory (coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)
      (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ P)) ≅
      pullback (simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P))
        (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ P)) := by
  let pF : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const F
  let pA : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const a
  let p := coprod.desc pF pA
  let fL : simplicialUndercategory p ⟶ simplicialUndercategory pF :=
    simplicialUndercategoryChange (r := pF) p coprod.inl (𝟙 P) (by rw [Category.comp_id]; exact coprod.inl_desc _ _)
  let fR : simplicialUndercategory p ⟶ simplicialUndercategory pA :=
    simplicialUndercategoryChange (r := pA) p coprod.inr (𝟙 P) (by rw [Category.comp_id]; exact coprod.inr_desc _ _)
  have hcomm : fL ≫ simplicialUndercategoryProjection pF = fR ≫ simplicialUndercategoryProjection pA := by
    rw [simplicialUndercategoryChange_projection, simplicialUndercategoryChange_projection]
  refine (IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk fL fR hcomm) fun s ↦ ?_)).isoPullback
  let T := s.pt
  let po := isPushout_coprod_simplicialJoin_right T
  let eL := simplicialUndercategoryHomEquiv pF T s.fst
  let eR := simplicialUndercategoryHomEquiv pA T s.snd
  have hagree : simplicialJoinInr (Δ[0] : SSet.{u + 1}) T ≫ eL.val =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) T ≫ eR.val := by
    rw [← simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryProjection_homEquiv]
    exact s.condition
  let extMap : simplicialJoin ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) T ⟶ P :=
    po.desc eL.val eR.val hagree
  have hextP : simplicialJoinInl _ T ≫ extMap = p := by
    apply coprod.hom_ext
    · rw [← Category.assoc, ← simplicialJoinInl_naturality (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) (𝟙 T),
        Category.assoc, po.inl_desc, eL.property, coprod.inl_desc]
    · rw [← Category.assoc, ← simplicialJoinInl_naturality (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) (𝟙 T),
        Category.assoc, po.inr_desc, eR.property, coprod.inr_desc]
  refine ⟨(simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩, ?_, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv pF T).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv pF T
      ((simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩ ≫ fL)).val = eL.val
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Category.comp_id]
    exact po.inl_desc _ _ _
  · apply (simplicialUndercategoryHomEquiv pA T).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv pA T
      ((simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩ ≫ fR)).val = eR.val
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Category.comp_id]
    exact po.inr_desc _ _ _
  · intro m hmL hmR
    apply (simplicialUndercategoryHomEquiv p T).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply po.hom_ext
    · rw [po.inl_desc]
      have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv pF T u).val) hmL
      simpa only [PullbackCone.mk_fst, fL, simplicialUndercategoryHomEquiv_change, Category.comp_id] using h
    · rw [po.inr_desc]
      have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv pA T u).val) hmR
      simpa only [PullbackCone.mk_snd, fR, simplicialUndercategoryHomEquiv_change, Category.comp_id] using h

private theorem undercategoryCoprodPullbackIso_hom_fst {P : SSet.{u + 1}} (F a : P _⦋0⦌) :
    (undercategoryCoprodPullbackIso F a).hom ≫
      pullback.fst (simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P))
        (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ P)) =
      simplicialUndercategoryChange (r := SSet.const F)
        (coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const a))
        coprod.inl (𝟙 P) (by rw [Category.comp_id]; exact coprod.inl_desc _ _) :=
  IsPullback.isoPullback_hom_fst _

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory `P` admitting small colimits, for any `F : P _⦋0⦌` and any `λ`-compact
object `a : P _⦋0⦌`, the coproduct cocone `F ⟶ F ⊔ a ⟵ a` yields a `λ`-compact object
`v_a = (F ⟶ F ⊔ a)` of the undercategory `P_{F/}`. -/
private theorem isKappaCompactObject_undercategory_coprod {P : SSet.{u + 1}} [P.Quasicategory]
    {μ : Cardinal.{u}} (hP : PresheafAmbient.AdmitsSmallColimits.{u} P)
    (F a : P _⦋0⦌) (ha : IsKappaCompactObject.{u + 1, u, u} μ a)
    (cCop : simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ⟶ P)
    (hcBase : simplicialRightConeDiagram.app _ ≫ cCop =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)
        (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ P))
    (hcCol : IsColimitDiagram cCop) :
    let eF : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ P :=
      simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
        cCop
    let v_a : (simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv (SSet.const F)).symm ⟨eF, by
        dsimp only [eF]
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
        change coprod.inl ≫ simplicialRightConeDiagram.app ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ≫ cCop =
          SSet.const F
        rw [hcBase, coprod.inl_desc]⟩
    IsKappaCompactObject.{u + 1, u, u} μ v_a := by
  intro eF v_a
  let pF : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const F
  let pA : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const a
  let U := simplicialUndercategory pF
  let : U.Quasicategory := quasicategory_simplicialUndercategory pF
  let π : U ⟶ P := simplicialUndercategoryProjection pF
  have hUCol : PresheafAmbient.AdmitsSmallColimits.{u} U :=
    admitsSmallColimits_simplicialUndercategory_of_diagram hP pF
  refine ⟨⟨inferInstance, ha.1.isRegular, fun _ d ↦ hUCol d⟩, fun {K} _ hK c hc ↦ ?_⟩
  rw [isColimitDiagram_compactTestCone_iff]
  have hcP : IsColimitDiagram (c ≫ π) :=
    (isColimitDiagram_iff_comp_of_isLeftFibration π
      (isLeftFibration_simplicialUndercategoryProjection pF)
      hK.isWeaklyContractible c).1 hc
  have haTest : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (simplicialUndercategoryProjection pA) (c ≫ π))
        (simplicialRightConeDiagram.app K)) :=
    (isColimitDiagram_compactTestCone_iff a (c ≫ π)).1 (ha.2 hK (c ≫ π) hcP)
  -- Connect `U_{v_a/}` to `U ×_P P_{a/}` over `U` via the two-step trivial-Kan-fibration zigzag
  -- `U_{v_a/} ≅ P_{eF/} ← P_{cCop/} → P_{(F,a)/} ≅ U ×_P P_{a/}`.
  let pBase := coprod.desc pF pA
  let r₁ : simplicialUndercategory cCop ⟶ simplicialUndercategory eF :=
    simplicialUndercategoryChange (r := eF) cCop
      (simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]))
      (𝟙 P) (by simp [eF])
  have hr₁ : trivialKanFibrations r₁ :=
    trivialKanFibrations_simplicialUndercategoryRestrict _ isRightAnodyne_coprod_inl_join cCop
  let r₂ : simplicialUndercategory cCop ⟶ simplicialUndercategory pBase :=
    simplicialUndercategoryChange (r := pBase) cCop (simplicialJoinInl _ Δ[0]) (𝟙 P) (by
      rw [Category.comp_id]; exact hcBase)
  have hr₂ : trivialKanFibrations r₂ := by
    let vCop : (simplicialUndercategory pBase) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv pBase).symm ⟨cCop, hcBase⟩
    have hInit : IsInfinityColimit pBase vCop :=
      (isInfinityColimit_iff_isColimitDiagram pBase vCop).2 (by simpa only [vCop, Equiv.apply_symm_apply])
    let pvCop : (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory pBase := SSet.const vCop
    have hTrivProj : trivialKanFibrations (simplicialUndercategoryProjection pvCop) :=
      (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection vCop).1 hInit
    let eIt := simplicialUndercategoryIteratedIso pvCop
    let cCopJ : simplicialJoin ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ⟶ P := cCop
    have hEqVal : (simplicialUndercategoryHomEquiv pBase Δ[0] pvCop).val = cCopJ := by
      dsimp only [pvCop, cCopJ]
      rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
      simp [vCop]
    let eC : simplicialUndercategory pvCop ≅ simplicialUndercategory cCopJ :=
      eIt ≪≫ eqToIso (congrArg simplicialUndercategory hEqVal)
    have hComp : eC.hom ≫ r₂ = simplicialUndercategoryProjection pvCop := by
      apply Yoneda.fullyFaithful.map_injective
      ext T g
      apply (simplicialUndercategoryHomEquiv pBase T.unop).injective
      apply Subtype.ext
      change (simplicialUndercategoryHomEquiv pBase T.unop ((g ≫ eC.hom) ≫ r₂)).val =
        (simplicialUndercategoryHomEquiv pBase T.unop (g ≫ simplicialUndercategoryProjection pvCop)).val
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
      have h2 : (simplicialUndercategoryHomEquiv cCopJ T.unop (g ≫ eC.hom)).val =
          (simplicialJoinAssociator _ Δ[0] T.unop).hom ≫
            (simplicialUndercategoryHomEquiv pBase _
              (simplicialUndercategoryHomEquiv pvCop T.unop g).val).val := by
        dsimp only [eC, Iso.trans_hom]
        rw [← Category.assoc]
        have hCast : ∀ {q₁ q₂ : simplicialJoin ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ⟶ P}
            (hq : q₁ = q₂) (m : T.unop ⟶ simplicialUndercategory q₁),
            (simplicialUndercategoryHomEquiv q₂ T.unop (m ≫ (eqToIso (congrArg simplicialUndercategory hq)).hom)).val =
              (simplicialUndercategoryHomEquiv q₁ T.unop m).val := by
          rintro q₁ _ rfl m; simp
        rw [hCast hEqVal, simplicialUndercategoryHomEquiv_comp_iteratedIso_hom]
      have hAssoc : simplicialJoinBifunctor.map (simplicialJoinInl ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ×ₘ 𝟙 T.unop) ≫
          (simplicialJoinAssociator ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] T.unop).hom =
          simplicialJoinBifunctor.map (𝟙 ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ×ₘ simplicialJoinInr Δ[0] T.unop) :=
        simplicialJoinMapInl_comp_associator ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] T.unop
      change simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 T.unop) ≫
          (simplicialUndercategoryHomEquiv cCopJ T.unop (g ≫ eC.hom)).val = _
      rw [h2, ← Category.assoc, hAssoc,
        simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryHomEquiv_naturality]
    rw [← trivialKanFibrations.cancel_left_of_respectsIso eC.hom r₂, hComp]
    exact hTrivProj
  -- Identify `U_{v_a/}` with `P_{eF/}` over `U`.
  let pVa : (Δ[0] : SSet.{u + 1}) ⟶ U := SSet.const v_a
  let eVaIt := simplicialUndercategoryIteratedIso pVa
  have hEqEF : (simplicialUndercategoryHomEquiv pF Δ[0] pVa).val = eF := by
    dsimp only [pVa]
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
    simp [v_a, pF]
  let eVa : simplicialUndercategory pVa ≅ simplicialUndercategory eF :=
    eVaIt ≪≫ eqToIso (congrArg simplicialUndercategory hEqEF)
  let πEF : simplicialUndercategory eF ⟶ U :=
    simplicialUndercategoryChange (r := pF) eF (simplicialJoinInl Δ[0] Δ[0]) (𝟙 P) (by
      rw [Category.comp_id, ← hEqEF]; exact (simplicialUndercategoryHomEquiv pF Δ[0] pVa).property)
  have hVaProj : eVa.hom ≫ πEF = simplicialUndercategoryProjection pVa := by
    apply Yoneda.fullyFaithful.map_injective
    ext T g
    apply (simplicialUndercategoryHomEquiv pF T.unop).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv pF T.unop ((g ≫ eVa.hom) ≫ πEF)).val =
      (simplicialUndercategoryHomEquiv pF T.unop (g ≫ simplicialUndercategoryProjection pVa)).val
    rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
    have hCast : ∀ {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ P}
        (hq : q₁ = q₂) (m : T.unop ⟶ simplicialUndercategory q₁),
        (simplicialUndercategoryHomEquiv q₂ T.unop (m ≫ (eqToIso (congrArg simplicialUndercategory hq)).hom)).val =
          (simplicialUndercategoryHomEquiv q₁ T.unop m).val := by
      rintro q₁ _ rfl m; simp
    have hAssoc : simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 T.unop) ≫
        (simplicialJoinAssociator Δ[0] Δ[0] T.unop).hom =
        simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ simplicialJoinInr Δ[0] T.unop) :=
      simplicialJoinMapInl_comp_associator Δ[0] Δ[0] T.unop
    change simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 T.unop) ≫
      (simplicialUndercategoryHomEquiv eF T.unop
        ((g ≫ eVaIt.hom) ≫ (eqToIso (congrArg simplicialUndercategory hEqEF)).hom)).val = _
    rw [hCast hEqEF, simplicialUndercategoryHomEquiv_comp_iteratedIso_hom, ← Category.assoc,
      hAssoc, simplicialUndercategoryProjection_homEquiv,
      simplicialUndercategoryHomEquiv_naturality]
  -- Projection from `P_{pBase/}` to `U` agrees with `undercategoryCoprodPullbackIso ≫ pullback.fst`.
  let πBase : simplicialUndercategory pBase ⟶ U :=
    simplicialUndercategoryChange (r := pF) pBase coprod.inl (𝟙 P) (by
      rw [Category.comp_id]; exact coprod.inl_desc _ _)
  let eBase := undercategoryCoprodPullbackIso F a
  have hBaseProj : eBase.hom ≫ pullback.fst π (simplicialUndercategoryProjection pA) =
      πBase :=
    undercategoryCoprodPullbackIso_hom_fst F a
  -- Compatibility of `r₁ ≫ πEF` and `r₂ ≫ πBase` over `U`.
  have hZigComm : r₁ ≫ πEF = r₂ ≫ πBase := by
    apply Yoneda.fullyFaithful.map_injective
    ext T g
    apply (simplicialUndercategoryHomEquiv pF T.unop).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv pF T.unop ((g ≫ r₁) ≫ πEF)).val =
      (simplicialUndercategoryHomEquiv pF T.unop ((g ≫ r₂) ≫ πBase)).val
    simp only [r₁, r₂, πEF, πBase, simplicialUndercategoryHomEquiv_change, Category.comp_id,
      ← Category.assoc, ← Functor.map_comp, prod_comp]
    congr 3
    exact simplicialJoinInl_naturality (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0])
      (𝟙 (Δ[0] : SSet.{u + 1}))
  -- Pull back the zigzag along `c : K▷ ⟶ U` and apply `geometric_pullback_fst_iff_of_trivialKanFibration_over`.
  have hIsoTriv {X Y : SSet.{u + 1}} (e : X ≅ Y) : trivialKanFibrations e.hom := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.rlp_of_isIso _ e.hom
  have hLiftTriv {A B : SSet.{u + 1}} {pA' : A ⟶ U} {pB' : B ⟶ U} {g : A ⟶ B}
      (hg : trivialKanFibrations g) (hcomm : g ≫ pB' = pA') :
      trivialKanFibrations (pullback.lift (pullback.fst pA' c ≫ g) (pullback.snd pA' c)
        (by rw [Category.assoc, hcomm, pullback.condition]) : pullback pA' c ⟶ pullback pB' c) := by
    let m : pullback pA' c ⟶ pullback pB' c :=
      pullback.lift (pullback.fst pA' c ≫ g) (pullback.snd pA' c)
        (by rw [Category.assoc, hcomm, pullback.condition])
    have hsq : pullback.fst pA' c ≫ g = m ≫ pullback.fst pB' c := (pullback.lift_fst _ _ _).symm
    have hpb : IsPullback (pullback.fst pA' c) m g (pullback.fst pB' c) :=
      IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hsq) fun s ↦
        ⟨pullback.lift s.fst (s.snd ≫ pullback.snd pB' c) (by
            rw [← hcomm, ← Category.assoc, s.condition, Category.assoc, pullback.condition,
              Category.assoc]),
          pullback.lift_fst _ _ _,
          pullback.hom_ext
            (by simp only [PullbackCone.mk_snd, Category.assoc, ← hsq, pullback.lift_fst_assoc, s.condition])
            (by simp only [PullbackCone.mk_snd, Category.assoc, m, pullback.lift_snd]),
          fun {k} hk₁ hk₂ ↦ by
            let k' : s.pt ⟶ pullback pA' c := k
            change k' = pullback.lift s.fst (s.snd ≫ pullback.snd pB' c) _
            apply pullback.hom_ext
            · exact hk₁.trans (pullback.lift_fst _ _ _).symm
            · have h := congrArg (· ≫ pullback.snd pB' c) hk₂
              simp only [PullbackCone.mk_snd, Category.assoc, m, pullback.lift_snd] at h
              exact h.trans (pullback.lift_snd _ _ _).symm⟩)
    exact trivialKanFibrations.of_isPullback hpb hg
  -- Step 1: `pVa ↔ πEF`
  have h1 := geometric_pullback_fst_iff_of_trivialKanFibration_over
    (hLiftTriv (hIsoTriv eVa) hVaProj) (pullback.lift_snd _ _ _) (simplicialRightConeDiagram.app K)
  -- Step 2: `r₁ ≫ πEF ↔ πEF`
  have h2 := geometric_pullback_fst_iff_of_trivialKanFibration_over
    (hLiftTriv (pA' := r₁ ≫ πEF) (pB' := πEF) hr₁ rfl)
    (pullback.lift_snd _ _ _) (simplicialRightConeDiagram.app K)
  -- Step 3: `r₁ ≫ πEF ↔ πBase`
  have h3 := geometric_pullback_fst_iff_of_trivialKanFibration_over
    (hLiftTriv hr₂ hZigComm.symm) (pullback.lift_snd _ _ _) (simplicialRightConeDiagram.app K)
  -- Step 4: `πBase ↔ pullback.fst π π_a`
  have h4 := geometric_pullback_fst_iff_of_trivialKanFibration_over
    (hLiftTriv (hIsoTriv eBase) hBaseProj) (pullback.lift_snd _ _ _)
    (simplicialRightConeDiagram.app K)
  -- Step 5: `pullback.fst π π_a ↔ π_a along (c ≫ π)` (pullback pasting)
  let mPaste : pullback (pullback.fst π (simplicialUndercategoryProjection pA)) c ⟶
      pullback (simplicialUndercategoryProjection pA) (c ≫ π) :=
    pullback.lift
      (pullback.fst _ _ ≫ pullback.snd π (simplicialUndercategoryProjection pA))
      (pullback.snd _ _)
      (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc])
  have hmPaste : IsIso mPaste := by
    let invPaste : pullback (simplicialUndercategoryProjection pA) (c ≫ π) ⟶
        pullback (pullback.fst π (simplicialUndercategoryProjection pA)) c :=
      pullback.lift
        (pullback.lift (pullback.snd _ _ ≫ c) (pullback.fst _ _)
          (by rw [Category.assoc, pullback.condition]))
        (pullback.snd _ _)
        (pullback.lift_fst _ _ _)
    refine ⟨⟨invPaste, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp [mPaste, invPaste, pullback.condition]
        · simp [mPaste, invPaste]
      · simp [mPaste, invPaste]
    · apply pullback.hom_ext
      · simp [mPaste, invPaste]
      · simp [mPaste, invPaste]
  have h5 := geometric_pullback_fst_iff_of_trivialKanFibration_over
    (hIsoTriv (asIso mPaste)) (pullback.lift_snd _ _ _) (simplicialRightConeDiagram.app K)
  exact h1.2 (h2.1 (h3.2 (h4.2 (h5.2 haTest))))

private theorem isWeaklyContractible_horn₂₀ : IsWeaklyContractible (Λ[2, 0] : SSet.{u + 1}) := by
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map]
  have hT : IsWeaklyContractible (Δ[2] : SSet.{u + 1}) := isWeaklyContractible_stdSimplex ⦋2⦌
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map] at hT
  have hAnod : anodyneExtensions (SSet.horn.{u + 1} 2 0).ι :=
    SSet.anodyneExtensions.horn_ι (0 : Fin 3)
  have hIso1 : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (SSet.horn.{u + 1} 2 0).ι) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions hAnod
  have hEq : stdSimplex.isTerminalObj₀.from (Λ[2, 0] : SSet.{u + 1}) =
      (SSet.horn.{u + 1} 2 0).ι ≫ stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u + 1}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hEq, Functor.map_comp]
  infer_instance

/-- Given a binary coproduct cone `cCop : (Δ[0] ⨿ Δ[0])▷ ⟶ P` on `(F, a)`, extract the vertex
`F ⟶ F ⊔ a` of `P_{F/}`. -/
private def undercategoryCoprodVertex {P : SSet.{u + 1}} (F a : P _⦋0⦌)
    (cCop : simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ⟶ P)
    (hcBase : simplicialRightConeDiagram.app _ ≫ cCop =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)
        (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ P)) :
    (simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv (SSet.const F)).symm
    ⟨simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
        cCop, by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change coprod.inl ≫ simplicialRightConeDiagram.app ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ≫ cCop =
        SSet.const F
      rw [hcBase, coprod.inl_desc]⟩

private theorem undercategoryCoprodVertex_proj {P : SSet.{u + 1}} (F a : P _⦋0⦌)
    (cCop : simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ⟶ P)
    (hcBase : simplicialRightConeDiagram.app _ ≫ cCop =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)
        (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ P)) :
    (simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌)
      (undercategoryCoprodVertex F a cCop hcBase) =
      SSet.yonedaEquiv (simplicialJoinInr ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ≫ cCop) := by
  have hv : SSet.yonedaEquiv.symm (undercategoryCoprodVertex F a cCop hcBase) ≫
      simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) =
      simplicialJoinInr ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ≫ cCop := by
    rw [simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
    simp only [undercategoryCoprodVertex, Equiv.apply_symm_apply]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have h2 := congrArg SSet.yonedaEquiv hv
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2

/-- The second coproduct injection `a ⟶ π(undercategoryCoprodVertex F a cCop hcBase)` in `P`. -/
private def undercategoryCoprodInr {P : SSet.{u + 1}} (F a : P _⦋0⦌)
    (cCop : simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ⟶ P)
    (hcBase : simplicialRightConeDiagram.app _ ≫ cCop =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)
        (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ P)) :
    Edge a
      ((simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌)
        (undercategoryCoprodVertex F a cCop hcBase)) :=
  Edge.mk
    (SSet.yonedaEquiv
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ cCop))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInl Δ[0] Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        exact simplicialJoinStdIso_zero_zero_inl.symm
      rw [h1, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change SSet.yonedaEquiv ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ≫
        simplicialRightConeDiagram.app ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ≫ cCop) = a
      rw [hcBase, coprod.inr_desc, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInr Δ[0] Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        exact simplicialJoinStdIso_zero_zero_inr.symm
      rw [h0, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      exact (undercategoryCoprodVertex_proj F a cCop hcBase).symm)

private def joinStd000Iso :
    simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) Δ[0] ≅ Δ[2] :=
  (simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 0).prod (Iso.refl Δ[0]))) ≪≫
    simplicialJoinStdIso 1 0

private theorem δ_two_comp_joinStd000Iso_inv :
    stdSimplex.δ (2 : Fin 3) ≫ joinStd000Iso.{u}.inv =
      (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        simplicialJoinInl (simplicialJoin Δ[0] Δ[0]) Δ[0] := by
  apply (Iso.comp_inv_eq joinStd000Iso.{u}).2
  rw [Category.assoc]
  apply (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 1} 0 0)).2
  change (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) =
    (simplicialJoinInl (simplicialJoin Δ[0] Δ[0]) Δ[0] ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 Δ[0])) ≫
      (simplicialJoinStdIso 1 0).hom
  rw [simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl]
  congr 1
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem δ_one_comp_joinStd000Iso_inv :
    stdSimplex.δ (1 : Fin 3) ≫ joinStd000Iso.{u}.inv =
      (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) := by
  apply (Iso.comp_inv_eq joinStd000Iso.{u}).2
  rw [Category.assoc]
  apply (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 1} 0 0)).2
  change (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) =
    (simplicialJoinBifunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 Δ[0])) ≫
      (simplicialJoinStdIso 1 0).hom
  have hM : simplicialJoinBifunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 Δ[0]) =
      simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ
        stdSimplex.map (𝟙 ⦋0⦌)) := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    apply Prod.ext
    · exact simplicialJoinStdIso_zero_zero_inl
    · rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _
  rw [hM, simplicialJoinStdIso_naturality]
  congr 1
  exact congrArg stdSimplex.map (by
    ext i
    fin_cases i
    · exact congrArg Fin.val (joinPointMap_castSucc (SimplexCategory.δ (1 : Fin 2)) 0).symm
    · exact congrArg Fin.val (joinPointMap_last (SimplexCategory.δ (1 : Fin 2))).symm)

private theorem δ_zero_comp_joinStd000Iso_inv :
    stdSimplex.δ (0 : Fin 3) ≫ joinStd000Iso.{u}.inv =
      (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) := by
  apply (Iso.comp_inv_eq joinStd000Iso.{u}).2
  rw [Category.assoc]
  apply (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 1} 0 0)).2
  change (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) =
    (simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 Δ[0])) ≫
      (simplicialJoinStdIso 1 0).hom
  have hM : simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 Δ[0]) =
      simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ
        stdSimplex.map (𝟙 ⦋0⦌)) := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    apply Prod.ext
    · exact simplicialJoinStdIso_zero_zero_inr
    · rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _
  rw [hM, simplicialJoinStdIso_naturality]
  congr 1
  exact congrArg stdSimplex.map (by
    ext i
    fin_cases i
    · exact congrArg Fin.val (joinPointMap_castSucc (SimplexCategory.δ (0 : Fin 2)) 0).symm
    · exact congrArg Fin.val (joinPointMap_last (SimplexCategory.δ (0 : Fin 2))).symm)

private theorem joinMap_inl_comp_side (side : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) :
    simplicialJoinBifunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (side ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0]) =
    simplicialJoinBifunctor.map
      ((side ≫ simplicialJoinInl ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0]) ×ₘ 𝟙 Δ[0]) := by
  rw [← CategoryTheory.Functor.map_comp]
  congr 1
  apply Prod.ext
  · exact simplicialJoinInl_naturality _ _
  · exact Category.id_comp _

private theorem joinMap_inr_comp_side (side : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) :
    simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (side ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0]) =
    simplicialJoinBifunctor.map (simplicialJoinInr ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ×ₘ 𝟙 Δ[0]) := by
  rw [← CategoryTheory.Functor.map_comp]
  congr 1
  apply Prod.ext
  · exact (simplicialJoinInr_naturality side (𝟙 Δ[0])).trans (Category.id_comp _)
  · exact Category.id_comp _

set_option maxHeartbeats 400000 in
/-- Universal property of a coproduct colimit cone `cCop : (Δ[0] ⨿ Δ[0])▷ ⟶ P` of `(F, a)` inside
the undercategory `P_{F/}`: given `z : P_{F/}` and an edge `g : a ⟶ π(z)` in `P`, there exists an
edge `e : v_a ⟶ z` in `P_{F/}` whose projection to `P` satisfies `ι_a ≫ π(e) = g` in
`P.HomotopyCategory`. -/
private theorem exists_undercategory_coprod_desc {P : SSet.{u + 1}} [P.Quasicategory]
    (F a : P _⦋0⦌)
    (cCop : simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ⟶ P)
    (hcBase : simplicialRightConeDiagram.app _ ≫ cCop =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)
        (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ P))
    (hcCol : IsColimitDiagram cCop)
    (z : (simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌)
    (g : Edge a ((simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app
      (op ⦋0⦌) z)) :
    ∃ e : Edge (undercategoryCoprodVertex F a cCop hcBase) z,
      HomotopyCategory.homMk (undercategoryCoprodInr F a cCop hcBase) ≫
        HomotopyCategory.homMk
          (e.map (simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P))) =
        HomotopyCategory.homMk g := by
  let eF : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ P :=
    simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
      cCop
  let v_a := undercategoryCoprodVertex F a cCop hcBase
  let ιA := undercategoryCoprodInr F a cCop hcBase
  let pF : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const F
  let pA : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const a
  let U := simplicialUndercategory pF
  let π : U ⟶ P := simplicialUndercategoryProjection pF
  let pBase := coprod.desc pF pA
  let r₁ : simplicialUndercategory cCop ⟶ simplicialUndercategory eF :=
    simplicialUndercategoryChange (r := eF) cCop
      (simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]))
      (𝟙 P) (by simp [eF])
  let r₂ : simplicialUndercategory cCop ⟶ simplicialUndercategory pBase :=
    simplicialUndercategoryChange (r := pBase) cCop (simplicialJoinInl _ Δ[0]) (𝟙 P) (by
      rw [Category.comp_id]; exact hcBase)
  have hr₂ : trivialKanFibrations r₂ := by
    let vCop : (simplicialUndercategory pBase) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv pBase).symm ⟨cCop, hcBase⟩
    have hInit : IsInfinityColimit pBase vCop :=
      (isInfinityColimit_iff_isColimitDiagram pBase vCop).2 (by simpa only [vCop, Equiv.apply_symm_apply])
    let pvCop : (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory pBase := SSet.const vCop
    have hTrivProj : trivialKanFibrations (simplicialUndercategoryProjection pvCop) :=
      (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection vCop).1 hInit
    let eIt := simplicialUndercategoryIteratedIso pvCop
    let cCopJ : simplicialJoin ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ⟶ P := cCop
    have hEqVal : (simplicialUndercategoryHomEquiv pBase Δ[0] pvCop).val = cCopJ := by
      dsimp only [pvCop, cCopJ]
      rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
      simp [vCop]
    let eC : simplicialUndercategory pvCop ≅ simplicialUndercategory cCopJ :=
      eIt ≪≫ eqToIso (congrArg simplicialUndercategory hEqVal)
    have hComp : eC.hom ≫ r₂ = simplicialUndercategoryProjection pvCop := by
      apply Yoneda.fullyFaithful.map_injective
      ext T m
      apply (simplicialUndercategoryHomEquiv pBase T.unop).injective
      apply Subtype.ext
      change (simplicialUndercategoryHomEquiv pBase T.unop ((m ≫ eC.hom) ≫ r₂)).val =
        (simplicialUndercategoryHomEquiv pBase T.unop (m ≫ simplicialUndercategoryProjection pvCop)).val
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
      have h2 : (simplicialUndercategoryHomEquiv cCopJ T.unop (m ≫ eC.hom)).val =
          (simplicialJoinAssociator _ Δ[0] T.unop).hom ≫
            (simplicialUndercategoryHomEquiv pBase _
              (simplicialUndercategoryHomEquiv pvCop T.unop m).val).val := by
        dsimp only [eC, Iso.trans_hom]
        rw [← Category.assoc]
        have hCast : ∀ {q₁ q₂ : simplicialJoin ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ⟶ P}
            (hq : q₁ = q₂) (k : T.unop ⟶ simplicialUndercategory q₁),
            (simplicialUndercategoryHomEquiv q₂ T.unop (k ≫ (eqToIso (congrArg simplicialUndercategory hq)).hom)).val =
              (simplicialUndercategoryHomEquiv q₁ T.unop k).val := by
          rintro q₁ _ rfl k; simp
        rw [hCast hEqVal, simplicialUndercategoryHomEquiv_comp_iteratedIso_hom]
      have hAssoc : simplicialJoinBifunctor.map (simplicialJoinInl ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ×ₘ 𝟙 T.unop) ≫
          (simplicialJoinAssociator ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] T.unop).hom =
          simplicialJoinBifunctor.map (𝟙 ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ×ₘ simplicialJoinInr Δ[0] T.unop) :=
        simplicialJoinMapInl_comp_associator ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] T.unop
      change simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 T.unop) ≫
          (simplicialUndercategoryHomEquiv cCopJ T.unop (m ≫ eC.hom)).val = _
      rw [h2, ← Category.assoc, hAssoc,
        simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryHomEquiv_naturality]
    rw [← trivialKanFibrations.cancel_left_of_respectsIso eC.hom r₂, hComp]
    exact hTrivProj
  -- Build the target vertex in `U ×_P P_{a/}` from `(z, g)`.
  let gA : (simplicialUndercategory pA) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv pA).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm g.edge, by
      rw [← Category.assoc]
      have h1 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
          stdSimplex.δ (1 : Fin 2) := simplicialJoinStdIso_zero_zero_inl
      rw [h1]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, g.src_eq, SSet.yonedaEquiv_const]⟩
  have hgA_proj : (simplicialUndercategoryProjection pA).app (op ⦋0⦌) gA = π.app (op ⦋0⦌) z := by
    have h1 : SSet.yonedaEquiv.symm gA ≫ simplicialUndercategoryProjection pA =
        SSet.const (π.app (op ⦋0⦌) z) := by
      rw [simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
      simp only [gA, Equiv.apply_symm_apply]
      rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inr]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, g.tgt_eq, SSet.yonedaEquiv_const]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h2
    exact h2
  let ptPb : (Δ[0] : SSet.{u + 1}) ⟶ pullback π (simplicialUndercategoryProjection pA) :=
    pullback.lift (SSet.const z) (SSet.const gA) (by
      rw [SSet.const_comp, SSet.const_comp, hgA_proj])
  let yBase : (simplicialUndercategory pBase) _⦋0⦌ :=
    SSet.yonedaEquiv (ptPb ≫ (undercategoryCoprodPullbackIso F a).inv)
  obtain ⟨w, hw⟩ := trivialKanFibrations_surjective_app hr₂ (op ⦋0⦌) yBase
  -- Map `w` through `r₁` and `eVa.inv` to get a vertex of `U_{v_a/}`, i.e., an edge `v_a ⟶ z` in `U`.
  let pVa : (Δ[0] : SSet.{u + 1}) ⟶ U := SSet.const v_a
  let eVaIt := simplicialUndercategoryIteratedIso pVa
  have hEqEF : (simplicialUndercategoryHomEquiv pF Δ[0] pVa).val = eF := by
    dsimp only [pVa]
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val]
    simp [v_a, undercategoryCoprodVertex, pF, eF]
  let eVa : simplicialUndercategory pVa ≅ simplicialUndercategory eF :=
    eVaIt ≪≫ eqToIso (congrArg simplicialUndercategory hEqEF)
  let uVert : (simplicialUndercategory pVa) _⦋0⦌ :=
    eVa.inv.app (op ⦋0⦌) (r₁.app (op ⦋0⦌) w)
  let eRaw : (Δ[1] : SSet.{u + 1}) ⟶ U := undercategoryEdge uVert
  have heSrc : U.δ (1 : Fin 2) (SSet.yonedaEquiv eRaw) = v_a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [eRaw]
    rw [LocalEquivalences.undercategoryEdge_source, SSet.yonedaEquiv_const]
  have heTgt : U.δ (0 : Fin 2) (SSet.yonedaEquiv eRaw) = z := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ eRaw =
        SSet.yonedaEquiv.symm uVert ≫ simplicialUndercategoryProjection pVa := by
      dsimp only [eRaw, undercategoryEdge]
      have hδ : stdSimplex.δ (0 : Fin 2) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInr Δ[0] Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
      rw [← Category.assoc, hδ, simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val]
    rw [h0]
    -- Show `uVert` projects to `z` via `r₂ w = yBase`.
    let πEF : simplicialUndercategory eF ⟶ U :=
      simplicialUndercategoryChange (r := pF) eF (simplicialJoinInl Δ[0] Δ[0]) (𝟙 P) (by
        rw [Category.comp_id, ← hEqEF]; exact (simplicialUndercategoryHomEquiv pF Δ[0] pVa).property)
    have hVaProj : eVa.hom ≫ πEF = simplicialUndercategoryProjection pVa := by
      apply Yoneda.fullyFaithful.map_injective
      ext T k
      apply (simplicialUndercategoryHomEquiv pF T.unop).injective
      apply Subtype.ext
      change (simplicialUndercategoryHomEquiv pF T.unop ((k ≫ eVa.hom) ≫ πEF)).val =
        (simplicialUndercategoryHomEquiv pF T.unop (k ≫ simplicialUndercategoryProjection pVa)).val
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
      have hCast : ∀ {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ P}
          (hq : q₁ = q₂) (m : T.unop ⟶ simplicialUndercategory q₁),
          (simplicialUndercategoryHomEquiv q₂ T.unop (m ≫ (eqToIso (congrArg simplicialUndercategory hq)).hom)).val =
            (simplicialUndercategoryHomEquiv q₁ T.unop m).val := by
        rintro q₁ _ rfl m; simp
      have hAssoc : simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 T.unop) ≫
          (simplicialJoinAssociator Δ[0] Δ[0] T.unop).hom =
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ simplicialJoinInr Δ[0] T.unop) :=
        simplicialJoinMapInl_comp_associator Δ[0] Δ[0] T.unop
      change simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 T.unop) ≫
        (simplicialUndercategoryHomEquiv eF T.unop
          ((k ≫ eVaIt.hom) ≫ (eqToIso (congrArg simplicialUndercategory hEqEF)).hom)).val = _
      rw [hCast hEqEF, simplicialUndercategoryHomEquiv_comp_iteratedIso_hom, ← Category.assoc,
        hAssoc, simplicialUndercategoryProjection_homEquiv,
        simplicialUndercategoryHomEquiv_naturality]
    let πBase : simplicialUndercategory pBase ⟶ U :=
      simplicialUndercategoryChange (r := pF) pBase coprod.inl (𝟙 P) (by
        rw [Category.comp_id]; exact coprod.inl_desc _ _)
    have hZig : r₁ ≫ πEF = r₂ ≫ πBase := by
      apply Yoneda.fullyFaithful.map_injective
      ext T k
      apply (simplicialUndercategoryHomEquiv pF T.unop).injective
      apply Subtype.ext
      change (simplicialUndercategoryHomEquiv pF T.unop ((k ≫ r₁) ≫ πEF)).val =
        (simplicialUndercategoryHomEquiv pF T.unop ((k ≫ r₂) ≫ πBase)).val
      simp only [r₁, r₂, πEF, πBase, simplicialUndercategoryHomEquiv_change, Category.comp_id,
        ← Category.assoc, ← Functor.map_comp, prod_comp]
      congr 3
      exact simplicialJoinInl_naturality (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0])
        (𝟙 (Δ[0] : SSet.{u + 1}))
    have hProjW : (simplicialUndercategoryProjection pVa).app (op ⦋0⦌) uVert =
        πBase.app (op ⦋0⦌) yBase := by
      rw [← hVaProj]
      change πEF.app (op ⦋0⦌) ((eVa.inv ≫ eVa.hom).app (op ⦋0⦌) (r₁.app (op ⦋0⦌) w)) = _
      rw [Iso.inv_hom_id]
      change (r₁ ≫ πEF).app (op ⦋0⦌) w = _
      rw [hZig]
      change πBase.app (op ⦋0⦌) (r₂.app (op ⦋0⦌) w) = _
      rw [hw]
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hProjW]
    have hBaseZ : SSet.yonedaEquiv.symm yBase ≫ πBase = SSet.const z := by
      dsimp only [yBase, πBase, pBase, pF]
      rw [Equiv.symm_apply_apply, Category.assoc, ← undercategoryCoprodPullbackIso_hom_fst F a,
        Iso.inv_hom_id_assoc]
      exact pullback.lift_fst _ _ _
    have h3 := congrArg SSet.yonedaEquiv hBaseZ
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h3
    exact h3
  let e : Edge v_a z := Edge.mk (SSet.yonedaEquiv eRaw) heSrc heTgt
  -- Extract the 2-simplex `ιA ≫ e.map π = g` from `w : P_{cCop/}` restricted along `coprod.inr`.
  let wMap : simplicialJoin (simplicialJoin ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0]) Δ[0] ⟶ P :=
    (simplicialUndercategoryVertexEquiv cCop w).val
  let tri : (Δ[2] : SSet.{u + 1}) ⟶ P :=
    joinStd000Iso.inv ≫
      simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
      wMap
  have hTri_d2 : P.δ (2 : Fin 3) (SSet.yonedaEquiv tri) = ιA.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [tri, ιA]
    have hwProp : simplicialJoinInl (simplicialJoin ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0]) Δ[0] ≫
        wMap = cCop := (simplicialUndercategoryVertexEquiv cCop w).property
    rw [← Category.assoc, δ_two_comp_joinStd000Iso_inv, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc,
      hwProp]
    rfl
  have hTri_d1 : P.δ (1 : Fin 3) (SSet.yonedaEquiv tri) = g.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hBaseA : simplicialJoinBifunctor.map
        (((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ≫
          simplicialJoinInl ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ wMap =
        (simplicialUndercategoryVertexEquiv pA gA).val := by
      have h1 : (simplicialUndercategoryHomEquiv pBase Δ[0] (SSet.yonedaEquiv.symm yBase)).val =
          simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 Δ[0]) ≫ wMap := by
        rw [← hw, ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change,
          Category.comp_id, ← simplicialUndercategoryVertexEquiv_apply_val]
      have h2 : SSet.yonedaEquiv.symm yBase ≫
          simplicialUndercategoryChange (r := pA) pBase coprod.inr (𝟙 P)
            (by rw [Category.comp_id]; exact coprod.inr_desc _ _) = SSet.const gA := by
        have hSnd : (undercategoryCoprodPullbackIso F a).hom ≫
            pullback.snd π (simplicialUndercategoryProjection pA) =
            simplicialUndercategoryChange (r := pA) pBase coprod.inr (𝟙 P)
              (by rw [Category.comp_id]; exact coprod.inr_desc _ _) :=
          IsPullback.isoPullback_hom_snd _
        dsimp only [yBase]
        rw [Equiv.symm_apply_apply, Category.assoc, ← hSnd, Iso.inv_hom_id_assoc]
        exact pullback.lift_snd _ _ _
      have h3 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv pA Δ[0] k).val) h2
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id, h1, ← Category.assoc] at h3
      have hM : simplicialJoinBifunctor.map
            ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
          simplicialJoinBifunctor.map (simplicialJoinInl ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ×ₘ 𝟙 Δ[0]) =
          simplicialJoinBifunctor.map
            (((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ≫
              simplicialJoinInl ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0]) ×ₘ 𝟙 Δ[0]) :=
        (simplicialJoinBifunctor.map_comp
          ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
          (simplicialJoinInl ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))).symm.trans
          (congrArg simplicialJoinBifunctor.map (Prod.ext rfl (Category.id_comp _)))
      rw [hM, ← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val] at h3
      exact h3
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ tri =
        (simplicialJoinStdIso.{u + 1} 0 0).inv ≫ (simplicialUndercategoryVertexEquiv pA gA).val := by
      calc stdSimplex.δ (1 : Fin 3) ≫ tri
          = (stdSimplex.δ (1 : Fin 3) ≫ joinStd000Iso.{u}.inv) ≫
              (simplicialJoinBifunctor.map (simplicialJoinBifunctor.map
                ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ wMap) := by
            dsimp only [tri]; rw [Category.assoc]
        _ = (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
              ((simplicialJoinBifunctor.map (simplicialJoinInl Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) ≫
                simplicialJoinBifunctor.map (simplicialJoinBifunctor.map
                  ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0])) ≫ wMap) := by
            rw [δ_one_comp_joinStd000Iso_inv, Category.assoc, Category.assoc]
        _ = (simplicialJoinStdIso.{u + 1} 0 0).inv ≫ (simplicialUndercategoryVertexEquiv pA gA).val := by
            rw [joinMap_inl_comp_side coprod.inr, hBaseA]
    rw [h1]
    simp only [gA, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have hTri_d0 : P.δ (0 : Fin 3) (SSet.yonedaEquiv tri) = (e.map π).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ tri =
        (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          simplicialJoinBifunctor.map (simplicialJoinInr ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
            wMap := by
      calc stdSimplex.δ (0 : Fin 3) ≫ tri
          = (stdSimplex.δ (0 : Fin 3) ≫ joinStd000Iso.{u}.inv) ≫
              (simplicialJoinBifunctor.map (simplicialJoinBifunctor.map
                ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ wMap) := by
            dsimp only [tri]; rw [Category.assoc]
        _ = (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
              ((simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) ≫
                simplicialJoinBifunctor.map (simplicialJoinBifunctor.map
                  ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0])) ≫ wMap) := by
            rw [δ_zero_comp_joinStd000Iso_inv, Category.assoc, Category.assoc]
        _ = (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
              simplicialJoinBifunctor.map (simplicialJoinInr ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
                wMap := by
            rw [joinMap_inr_comp_side coprod.inr]
    rw [h1]
    have hePi : (e.map π).edge = SSet.yonedaEquiv (eRaw ≫ π) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [hePi]
    congr 1
    dsimp only [eRaw, undercategoryEdge]
    rw [Category.assoc]
    congr 1
    have hu : (simplicialUndercategoryVertexEquiv pVa uVert).val ≫ π =
        simplicialJoinInr Δ[0] (simplicialJoin Δ[0] Δ[0]) ≫
          (simplicialUndercategoryHomEquiv pF _ (simplicialUndercategoryVertexEquiv pVa uVert).val).val :=
      simplicialUndercategoryProjection_homEquiv _ _
    rw [hu]
    have hCast : ∀ {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ P}
        (hq : q₁ = q₂) (k : (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory q₁),
        (simplicialUndercategoryHomEquiv q₂ Δ[0] (k ≫ (eqToIso (congrArg simplicialUndercategory hq)).hom)).val =
          (simplicialUndercategoryHomEquiv q₁ Δ[0] k).val := by
      rintro q₁ _ rfl k; simp
    have huVal : (simplicialJoinAssociator Δ[0] Δ[0] Δ[0]).hom ≫
        (simplicialUndercategoryHomEquiv pF _ (simplicialUndercategoryVertexEquiv pVa uVert).val).val =
        simplicialJoinBifunctor.map
          (simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0]) ≫
          wMap := by
      have h1 : SSet.yonedaEquiv.symm uVert ≫ eVa.hom = SSet.yonedaEquiv.symm w ≫ r₁ := by
        dsimp only [uVert]
        rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h2 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv eF Δ[0] k).val) h1
      rw [simplicialUndercategoryHomEquiv_change, Category.comp_id,
        ← simplicialUndercategoryVertexEquiv_apply_val] at h2
      dsimp only [eVa, Iso.trans_hom] at h2
      rw [← Category.assoc, hCast hEqEF, simplicialUndercategoryHomEquiv_comp_iteratedIso_hom,
        ← simplicialUndercategoryVertexEquiv_apply_val] at h2
      exact h2
    have hMapInr : simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] Δ[0] ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinAssociator Δ[0] Δ[0] Δ[0]).hom =
        simplicialJoinInr Δ[0] (simplicialJoin Δ[0] Δ[0]) :=
      simplicialJoinMapInr_comp_associator Δ[0] Δ[0] Δ[0]
    rw [← hMapInr, Category.assoc, huVal, ← Category.assoc, joinMap_inr_comp_side coprod.inl]
  exact ⟨e, HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv tri) hTri_d2 hTri_d0 hTri_d1)⟩

/-- Convert a 1-simplex morphism `f : Δ[1] ⟶ C` into a `SSet.Edge` between its endpoints. -/
private def edgeOfMap {C : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ C) :
    Edge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) :=
  Edge.mk (SSet.yonedaEquiv f)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp])

/-- Commutativity in `C.HomotopyCategory` of a square `s : Δ[1] ⊗ Δ[1] ⟶ C`:
`(arrowSquareHorizontal 0 ≫ s) ≫ (arrowSquareVertical 1 ≫ s) =
 (arrowSquareVertical 0 ≫ s) ≫ (arrowSquareHorizontal 1 ≫ s)`. -/
private theorem square_homMk_comm {C : SSet.{u + 1}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) :
    let v00 := s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
    let v10 := s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
    let v01 := s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)
    let v11 := s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
    let h0 : Edge v00 v10 := Edge.mk (SSet.yonedaEquiv (arrowSquareHorizontal 0 ≫ s))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 0 =
            SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
          rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 0 =
            SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
    let h1 : Edge v01 v11 := Edge.mk (SSet.yonedaEquiv (arrowSquareHorizontal 1 ≫ s))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 1 =
            SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
          rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 1 =
            SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
    let l0 : Edge v00 v01 := Edge.mk (SSet.yonedaEquiv (arrowSquareVertical 0 ≫ s))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareVertical.{u + 1} 0 =
            SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
          rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical.{u + 1} 0 =
            SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
    let l1 : Edge v10 v11 := Edge.mk (SSet.yonedaEquiv (arrowSquareVertical 1 ≫ s))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareVertical.{u + 1} 1 =
            SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
          rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical.{u + 1} 1 =
            SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
    HomotopyCategory.homMk h0 ≫ HomotopyCategory.homMk l1 =
      HomotopyCategory.homMk l0 ≫ HomotopyCategory.homMk h1 := by
  intro v00 v10 v01 v11 h0 h1 l0 l1
  let diag : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 Δ[1]) (𝟙 Δ[1])
  let dEdge : Edge v00 v11 := Edge.mk (SSet.yonedaEquiv (diag ≫ s))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have : stdSimplex.δ (1 : Fin 2) ≫ diag =
          SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
      rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have : stdSimplex.δ (0 : Fin 2) ≫ diag =
          SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
      rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
  let t0 : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let t1 : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  have ht0 : Edge.CompStruct h0 l1 dEdge := Edge.CompStruct.mk (SSet.yonedaEquiv (t0 ≫ s))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      congr 2; apply CartesianMonoidalCategory.hom_ext
      · simp only [t0, arrowSquareHorizontal, Category.assoc, lift_fst]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      · simp only [t0, arrowSquareHorizontal, Category.assoc, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      congr 2; apply CartesianMonoidalCategory.hom_ext
      · simp only [t0, arrowSquareVertical, Category.assoc, lift_fst]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      · simp only [t0, arrowSquareVertical, Category.assoc, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      congr 2; apply CartesianMonoidalCategory.hom_ext
      · simp only [t0, diag, Category.assoc, lift_fst]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      · simp only [t0, diag, Category.assoc, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have ht1 : Edge.CompStruct l0 h1 dEdge := Edge.CompStruct.mk (SSet.yonedaEquiv (t1 ≫ s))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      congr 2; apply CartesianMonoidalCategory.hom_ext
      · simp only [t1, arrowSquareVertical, Category.assoc, lift_fst]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      · simp only [t1, arrowSquareVertical, Category.assoc, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      congr 2; apply CartesianMonoidalCategory.hom_ext
      · simp only [t1, arrowSquareHorizontal, Category.assoc, lift_fst]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      · simp only [t1, arrowSquareHorizontal, Category.assoc, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      congr 2; apply CartesianMonoidalCategory.hom_ext
      · simp only [t1, diag, Category.assoc, lift_fst]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      · simp only [t1, diag, Category.assoc, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  exact (HomotopyCategory.homMk_comp_homMk ht0).trans (HomotopyCategory.homMk_comp_homMk ht1).symm

/-- A 2-simplex `σ : Δ[2] ⟶ P` with initial vertex `F` induces a 1-simplex in `P_{F/}` whose
source is `δ₂ ≫ σ`, target is `δ₁ ≫ σ`, and projection to `P` is `δ₀ ≫ σ`. -/
private def undercategoryEdgeOfTriangle {P : SSet.{u + 1}} (F : P _⦋0⦌)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ P)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const F) :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) :=
  (simplicialUndercategoryHomEquiv (SSet.const F) Δ[1]).symm
    ⟨(simplicialJoinStdIso 0 1).hom ≫ σ, by
      rw [← Category.assoc, simplicialJoinStdIso_inl]
      have hInl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [hInl, Category.assoc, h0]⟩

private theorem undercategoryEdgeOfTriangle_proj {P : SSet.{u + 1}} (F : P _⦋0⦌)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ P)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const F) :
    undercategoryEdgeOfTriangle F σ h0 ≫ simplicialUndercategoryProjection (SSet.const F) =
      stdSimplex.δ (0 : Fin 3) ≫ σ := by
  dsimp only [undercategoryEdgeOfTriangle]
  rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc,
    simplicialJoinStdIso_inr]
  congr 1
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem undercategoryEdgeOfTriangle_src {P : SSet.{u + 1}} (F : P _⦋0⦌)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ P)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const F) :
    undercategoryEdge
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ undercategoryEdgeOfTriangle F σ h0)) =
      stdSimplex.δ (2 : Fin 3) ≫ σ := by
  dsimp only [undercategoryEdge, undercategoryEdgeOfTriangle]
  rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
    simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
    ← Category.assoc]
  have h1 : (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      (simplicialJoinStdIso 0 1).hom = stdSimplex.δ (2 : Fin 3) := by
    apply (Iso.inv_comp_eq _).2
    have hNat := simplicialJoinStdIso_naturality.{u + 1} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hNat
    change simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).hom = _
    rw [hNat]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  rw [Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv]
  exact congrArg (· ≫ σ) h1

private theorem undercategoryEdgeOfTriangle_tgt {P : SSet.{u + 1}} (F : P _⦋0⦌)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ P)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const F) :
    undercategoryEdge
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ undercategoryEdgeOfTriangle F σ h0)) =
      stdSimplex.δ (1 : Fin 3) ≫ σ := by
  dsimp only [undercategoryEdge, undercategoryEdgeOfTriangle]
  rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
    simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
    ← Category.assoc]
  have h1 : (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      (simplicialJoinStdIso 0 1).hom = stdSimplex.δ (1 : Fin 3) := by
    apply (Iso.inv_comp_eq _).2
    have hNat := simplicialJoinStdIso_naturality.{u + 1} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hNat
    change simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).hom = _
    rw [hNat]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  rw [Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv]
  exact congrArg (· ≫ σ) h1

/-- Any 1-simplex `e : Δ[1] ⟶ P_{F/}` gives a 2-simplex `σ : Δ[2] ⟶ P` whose three faces are
`δ₂ = undercategoryEdge (src e)`, `δ₀ = e ≫ π`, and `δ₁ = undercategoryEdge (tgt e)`. -/
private theorem triangle_of_undercategoryEdge {P : SSet.{u + 1}} (F : P _⦋0⦌)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)) :
    let σ : (Δ[2] : SSet.{u + 1}) ⟶ P :=
      (simplicialJoinStdIso 0 1).inv ≫ (simplicialUndercategoryHomEquiv (SSet.const F) Δ[1] e).val
    stdSimplex.δ (2 : Fin 3) ≫ σ =
        undercategoryEdge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = e ≫ simplicialUndercategoryProjection (SSet.const F) ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ =
        undercategoryEdge (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) := by
  intro σ
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [σ, undercategoryEdge]
    rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
      simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (Iso.comp_inv_eq (simplicialJoinStdIso.{u + 1} 0 1)).2
    rw [Category.assoc]
    apply (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 1} 0 0)).2
    have hNat := simplicialJoinStdIso_naturality.{u + 1} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hNat
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).hom
    rw [hNat]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  · dsimp only [σ]
    rw [simplicialUndercategoryProjection_homEquiv, ← Category.assoc]
    congr 1
    apply (Iso.comp_inv_eq (simplicialJoinStdIso.{u + 1} 0 1)).2
    rw [simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  · dsimp only [σ, undercategoryEdge]
    rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
      simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (Iso.comp_inv_eq (simplicialJoinStdIso.{u + 1} 0 1)).2
    rw [Category.assoc]
    apply (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 1} 0 0)).2
    have hNat := simplicialJoinStdIso_naturality.{u + 1} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hNat
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).hom
    rw [hNat]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem isKappaCompactObject_of_le_local {C : SSet.{u + 1}} {κ τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ) {x : C _⦋0⦌}
    (hx : IsKappaCompactObject.{u + 1, u, u} κ x) :
    IsKappaCompactObject.{u + 1, u, u} τ x :=
  ⟨⟨hx.1.quasicategory, hτ, fun hK d ↦ hx.1.exists_colimit (IsKappaFiltered.of_le hK hx.1.isRegular hκτ) d⟩,
    fun hK c hc ↦ hx.2 (IsKappaFiltered.of_le hK hx.1.isRegular hκτ) c hc⟩

private theorem yonedaEquiv_const_one {C : SSet.{u + 1}} (x : C _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ C) = (Edge.id x).edge := by
  rw [Edge.id_edge]
  change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ (0 : Fin 1)).op x
  have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by decide
  rw [h]

private def coprodPointObjEquiv (d : SimplexCategoryᵒᵖ) :
    (((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]).obj d) ≃
      (((Δ[0] : SSet.{u + 1}).obj d) ⊕ ((Δ[0] : SSet.{u + 1}).obj d)) :=
  ((Limits.PreservesColimitPair.iso
      ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d)
      (Δ[0] : SSet.{u + 1}) Δ[0]).symm ≪≫
    Limits.Types.binaryCoproductIso ((Δ[0] : SSet.{u + 1}).obj d)
      ((Δ[0] : SSet.{u + 1}).obj d)).toEquiv

private theorem coprodPointObjEquiv_symm_inl (d : SimplexCategoryᵒᵖ)
    (y : (Δ[0] : SSet.{u + 1}).obj d) :
    (coprodPointObjEquiv d).symm (Sum.inl y) =
      (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app d y := by
  let F := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d
  have h1 : (TypeCat.ofHom Sum.inl ≫
      (Limits.Types.binaryCoproductIso ((Δ[0] : SSet.{u + 1}).obj d)
        ((Δ[0] : SSet.{u + 1}).obj d)).inv ≫
      (Limits.PreservesColimitPair.iso F (Δ[0] : SSet.{u + 1}) Δ[0]).hom) =
      F.map (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) := by
    rw [← Category.assoc, Limits.Types.binaryCoproductIso_inl_comp_inv]
    change coprod.inl ≫ Limits.coprodComparison F (Δ[0] : SSet.{u + 1}) Δ[0] = _
    exact Limits.inl_coprodComparison F (Δ[0] : SSet.{u + 1}) Δ[0]
  exact ConcreteCategory.congr_hom h1 y

private theorem coprodPointObjEquiv_symm_inr (d : SimplexCategoryᵒᵖ)
    (y : (Δ[0] : SSet.{u + 1}).obj d) :
    (coprodPointObjEquiv d).symm (Sum.inr y) =
      (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app d y := by
  let F := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d
  have h1 : (TypeCat.ofHom Sum.inr ≫
      (Limits.Types.binaryCoproductIso ((Δ[0] : SSet.{u + 1}).obj d)
        ((Δ[0] : SSet.{u + 1}).obj d)).inv ≫
      (Limits.PreservesColimitPair.iso F (Δ[0] : SSet.{u + 1}) Δ[0]).hom) =
      F.map (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) := by
    rw [← Category.assoc, Limits.Types.binaryCoproductIso_inr_comp_inv]
    change coprod.inr ≫ Limits.coprodComparison F (Δ[0] : SSet.{u + 1}) Δ[0] = _
    exact Limits.inr_coprodComparison F (Δ[0] : SSet.{u + 1}) Δ[0]
  exact ConcreteCategory.congr_hom h1 y

private theorem coprod_point_vertex_cases (x : ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) _⦋0⦌) :
    x = (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) ∨
      x = (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) := by
  have he : ∀ y : (Δ[0] : SSet.{u + 1}) _⦋0⦌, y = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
    fun y ↦ stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rcases h : coprodPointObjEquiv (op ⦋0⦌) x with y | y
  · left
    have hx : x = (coprodPointObjEquiv (op ⦋0⦌)).symm (Sum.inl y) := by
      rw [← h, Equiv.symm_apply_apply]
    rw [hx, he y, coprodPointObjEquiv_symm_inl]
  · right
    have hx : x = (coprodPointObjEquiv (op ⦋0⦌)).symm (Sum.inr y) := by
      rw [← h, Equiv.symm_apply_apply]
    rw [hx, he y, coprodPointObjEquiv_symm_inr]

/-- Helper: `Δ[0] ⨿ Δ[0]` is `u`-small (in fact finite). -/
private instance small_coprod_point :
    FunctorToTypes.Small.{u} ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) := by
  intro d
  exact small_of_injective (coprodPointObjEquiv d).injective

private theorem hasCardinalLT_N_coprod_point {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasCardinalLT ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]).N κ := by
  have hFin : Finite ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]).N := by
    let f : ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]).N → Bool := fun s ↦
      Sum.elim (fun _ ↦ false) (fun _ ↦ true) (coprodPointObjEquiv (op ⦋s.dim⦌) s.simplex)
    have hdim0 : ∀ (n : ℕ) (x : ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) _⦋n⦌),
        x ∉ ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]).degenerate n → n = 0 := by
      intro n x hx
      cases n with
      | zero => rfl
      | succ k =>
        exfalso
        apply hx
        rw [SSet.mem_degenerate_iff]
        let y0 : (Δ[0] : SSet.{u + 1}) _⦋k⦌ :=
          (Δ[0] : SSet.{u + 1}).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
            (stdSimplex.obj₀Equiv.symm 0)
        rcases hEq : coprodPointObjEquiv (op ⦋k + 1⦌) x with y | y
        · have hs : x = (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋k + 1⦌) y := by
            rw [← coprodPointObjEquiv_symm_inl, ← hEq, Equiv.symm_apply_apply]
          refine ⟨k, Nat.lt_succ_self k, SimplexCategory.σ (0 : Fin (k + 1)), inferInstance,
            (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋k⦌) y0, ?_⟩
          rw [hs]
          have hNat := ConcreteCategory.congr_hom
            ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).naturality
              (SimplexCategory.σ (0 : Fin (k + 1))).op) y0
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNat
          rw [← hNat]
          congr 1; apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
        · have hs : x = (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋k + 1⦌) y := by
            rw [← coprodPointObjEquiv_symm_inr, ← hEq, Equiv.symm_apply_apply]
          refine ⟨k, Nat.lt_succ_self k, SimplexCategory.σ (0 : Fin (k + 1)), inferInstance,
            (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋k⦌) y0, ?_⟩
          rw [hs]
          have hNat := ConcreteCategory.congr_hom
            ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).naturality
              (SimplexCategory.σ (0 : Fin (k + 1))).op) y0
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hNat
          rw [← hNat]
          congr 1; apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
    have hf : Function.Injective f := by
      intro s₁ s₂ h
      cases s₁ with
      | mk d₁ x₁ =>
        cases s₂ with
        | mk d₂ x₂ =>
          have hd₁ : d₁ = 0 := hdim0 d₁ x₁.val x₁.property
          have hd₂ : d₂ = 0 := hdim0 d₂ x₂.val x₂.property
          subst hd₁ hd₂
          congr 1
          apply (coprodPointObjEquiv (op ⦋0⦌)).injective
          change Sum.elim (fun _ ↦ false) (fun _ ↦ true) (coprodPointObjEquiv (op ⦋0⦌) x₁.val) =
            Sum.elim (fun _ ↦ false) (fun _ ↦ true) (coprodPointObjEquiv (op ⦋0⦌) x₂.val) at h
          cases h₁ : coprodPointObjEquiv (op ⦋0⦌) x₁.val with
          | inl a₁ =>
            cases h₂ : coprodPointObjEquiv (op ⦋0⦌) x₂.val with
            | inl a₂ =>
              congr 1; apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
            | inr a₂ => rw [h₁, h₂] at h; exact absurd h Bool.false_ne_true
          | inr a₁ =>
            cases h₂ : coprodPointObjEquiv (op ⦋0⦌) x₂.val with
            | inl a₂ => rw [h₁, h₂] at h; exact absurd h Bool.false_ne_true.symm
            | inr a₂ =>
              congr 1; apply stdSimplex.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _
    exact Finite.of_injective f hf
  have hlt : Cardinal.mk ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]).N < Cardinal.lift.{u + 1} κ := by
    refine lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) ?_
    simpa [Cardinal.lift_aleph0] using Cardinal.lift_le.{u + 1}.2 hκ.aleph0_le
  exact (hasCardinalLT_lift_iff _ _).1 ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hlt)

private theorem undercategoryEdge_injective {P : SSet.{u + 1}} (F : P _⦋0⦌) :
    Function.Injective (undercategoryEdge (C := P) (c := F)) := by
  intro x y h
  apply (simplicialUndercategoryVertexEquiv (SSet.const F)).injective
  apply Subtype.ext
  exact (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv).1 h

private theorem undercategoryEdge_tgt_eq_proj {P : SSet.{u + 1}} (F : P _⦋0⦌)
    (v : (simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ undercategoryEdge v) =
      (simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌) v := by
  dsimp only [undercategoryEdge]
  have h0 : stdSimplex.δ (0 : Fin 2) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInr Δ[0] Δ[0] := by
    apply (Iso.comp_inv_eq _).2
    exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
  rw [← Category.assoc, h0, simplicialUndercategoryVertexEquiv_apply_val,
    ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

set_option maxHeartbeats 600000 in
/-- **Lemma 1.2 (Extension step in the undercategory `P_{F/}`).**
Given a strongly saturated class `S` in a quasicategory `P` with small colimits, regular cardinals
`μ ≤ τ`, `F ∈ P^τ`, an arrow `t : a ⟶ b` in `S` with `a, b ∈ P^μ`, a vertex `v = (F ⟶ π v)` in
`P_{F/}` with `v ∈ S`, `v ∈ (P_{F/})^μ`, `π v ∈ P^τ`, and a morphism `u : a ⟶ π v` in `P`, there
exists a morphism `e : v ⟶ v'` in `P_{F/}` with `v' ∈ S`, `v' ∈ (P_{F/})^μ`, `π v' ∈ P^τ` such that
`u ≫ π(e)` extends along `t` in `P.HomotopyCategory`. -/
private theorem exists_pushout_in_undercategory_of_compact
    {P : SSet.{u + 1}} [P.Quasicategory]
    (hPCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ P)}
    (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    {μ τ : Cardinal.{u}} (hμ : μ.IsRegular) (hτ : τ.IsRegular) (hμτ : μ ≤ τ)
    {F : P _⦋0⦌} (hF : IsKappaCompactObject.{u + 1, u, u} τ F)
    {a b : P _⦋0⦌} (t : Edge a b) (ht : SSet.yonedaEquiv.symm t.edge ∈ S)
    (ha : IsKappaCompactObject.{u + 1, u, u} μ a)
    (hb : IsKappaCompactObject.{u + 1, u, u} μ b)
    (v : (simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌)
    (hvS : undercategoryEdge v ∈ S)
    (hvμ : IsKappaCompactObject.{u + 1, u, u} μ v)
    (hvτ : IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌) v))
    (u : Edge a ((simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌) v)) :
    ∃ (v' : (simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)) _⦋0⦌)
      (e : Edge v v')
      (w : Edge b ((simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌) v')),
      undercategoryEdge v' ∈ S ∧
      IsKappaCompactObject.{u + 1, u, u} μ v' ∧
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌) v') ∧
      HomotopyCategory.homMk t ≫ HomotopyCategory.homMk w =
        HomotopyCategory.homMk u ≫
          HomotopyCategory.homMk
            (e.map (simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P))) := by
  let pF : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const F
  let U := simplicialUndercategory pF
  let π : U ⟶ P := simplicialUndercategoryProjection pF
  let : U.Quasicategory := quasicategory_simplicialUndercategory pF
  have hUCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} U :=
    admitsSmallColimits_simplicialUndercategory_of_diagram hPCol pF
  have hUμ : HasSmallKappaFilteredColimits.{u + 1, u, u} U μ :=
    ⟨inferInstance, hμ, fun _ d ↦ hUCol d⟩
  have hPμ : HasSmallKappaFilteredColimits.{u + 1, u, u} P μ :=
    ⟨inferInstance, hμ, fun _ d ↦ hPCol d⟩
  have hPτ : HasSmallKappaFilteredColimits.{u + 1, u, u} P τ :=
    ⟨inferInstance, hτ, fun _ d ↦ hPCol d⟩
  have hSClass : StronglySaturatedClasses.IsStronglySaturatedClass.{u + 1, u} S :=
    (StronglySaturatedClasses.isStronglySaturatedClass_iff_localEquivalences S).2 hS
  -- Step 1: Take the binary coproduct of `(id_F, t)` in `Fun(Δ[1], P)`.
  let vIdF : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj P :=
    curry (snd (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.const F)
  let vT : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj P :=
    curry (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.yonedaEquiv.symm t.edge)
  let dArr : (Δ[0] : SSet.{u + 1}) ⨿ Δ[0] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj P :=
    coprod.desc vIdF vT
  have hvIdF_ep (i : Fin 2) : vIdF ≫ arrowEndpoint P i = SSet.const F := by
    dsimp only [vIdF]
    rw [curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_snd, Category.id_comp]
  have hvT_ep0 : vT ≫ arrowEndpoint P 0 = SSet.const a := by
    dsimp only [vT]
    rw [curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_fst]
    apply SSet.yonedaEquiv.injective
    have : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      (stdSimplex.δ_one_eq_const).symm
    rw [this, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.src_eq, SSet.yonedaEquiv_const]
  have hvT_ep1 : vT ≫ arrowEndpoint P 1 = SSet.const b := by
    dsimp only [vT]
    rw [curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_fst]
    apply SSet.yonedaEquiv.injective
    have : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      (stdSimplex.δ_zero_eq_const).symm
    rw [this, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.tgt_eq, SSet.yonedaEquiv_const]
  have hdArr0 : dArr ≫ arrowEndpoint P 0 =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const a) := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc]; exact hvIdF_ep 0
    · rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc]; exact hvT_ep0
  have hdArr1 : dArr ≫ arrowEndpoint P 1 =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const b) := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc]; exact hvIdF_ep 1
    · rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc]; exact hvT_ep1
  obtain ⟨qArr, hqArrBase, hqArrCol⟩ :=
    exists_colimitDiagram_functorSimplicialSet (S := (Δ[1] : SSet.{u + 1})) (D := P) dArr
      (fun s ↦ hPCol (dArr ≫ evalAtVertex s P))
  have hqArrEval (i : Fin 2) : IsColimitDiagram (qArr ≫ arrowEndpoint P i) := by
    have hAll := (isColimitDiagram_functorSimplicialSet_iff qArr (fun s ↦ by
      obtain ⟨c', hc', hc'Col⟩ := hPCol (dArr ≫ evalAtVertex s P)
      exact ⟨c', by rw [hqArrBase]; exact hc', hc'Col⟩)).1 hqArrCol
    exact hAll (stdSimplex.obj₀Equiv.symm i)
  let cA : simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ⟶ P := qArr ≫ arrowEndpoint P 0
  let cB : simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ⟶ P := qArr ≫ arrowEndpoint P 1
  have hcABase : simplicialRightConeDiagram.app _ ≫ cA =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const a) := by
    dsimp only [cA]; rw [← Category.assoc, hqArrBase, hdArr0]
  have hcBBase : simplicialRightConeDiagram.app _ ≫ cB =
      coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const b) := by
    dsimp only [cB]; rw [← Category.assoc, hqArrBase, hdArr1]
  have hcACol : IsColimitDiagram cA := hqArrEval 0
  have hcBCol : IsColimitDiagram cB := hqArrEval 1
  -- The apex arrow `eCop` belongs to `S` since `S` is strongly saturated.
  let eCop : (Δ[1] : SSet.{u + 1}) ⟶ P :=
    edgeOfArrowVertex (qArr.app (op ⦋0⦌) (simplicialRightConeVertex _))
  have heCop_mem : eCop ∈ S := by
    refine hS.colimit (K := (Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) (q := qArr) inferInstance hqArrCol ?_
    intro x
    rw [hqArrBase]
    rcases coprod_point_vertex_cases x with rfl | rfl
    · have hVal : dArr.app (op ⦋0⦌) ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 Δ[0]))) = SSet.yonedaEquiv vIdF := by
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.id_comp]
        exact congrArg SSet.yonedaEquiv (coprod.inl_desc vIdF vT)
      change edgeOfArrowVertex (dArr.app (op ⦋0⦌)
        ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))))) ∈ S
      rw [hVal]
      have hEdge : edgeOfArrowVertex (SSet.yonedaEquiv vIdF) = SSet.const F := by
        dsimp only [edgeOfArrowVertex, vIdF]
        rw [Equiv.symm_apply_apply, uncurry_curry, lift_snd_assoc, SSet.comp_const]
      rw [hEdge]
      exact hSClass.mem_of_isEquivalenceEdge hPCol (isEquivalenceEdge_const F)
    · have hVal : dArr.app (op ⦋0⦌) ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 Δ[0]))) = SSet.yonedaEquiv vT := by
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.id_comp]
        exact congrArg SSet.yonedaEquiv (coprod.inr_desc vIdF vT)
      change edgeOfArrowVertex (dArr.app (op ⦋0⦌)
        ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))))) ∈ S
      rw [hVal]
      have hEdge : edgeOfArrowVertex (SSet.yonedaEquiv vT) = SSet.yonedaEquiv.symm t.edge := by
        dsimp only [edgeOfArrowVertex, vT]
        rw [Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]
      rw [hEdge]
      exact ht
  -- Step 2: Compactness of `v_a`, `v_b` in `U^μ` and `Fa`, `Fb` in `P^τ`.
  let v_a := undercategoryCoprodVertex F a cA hcABase
  let v_b := undercategoryCoprodVertex F b cB hcBBase
  let ιA := undercategoryCoprodInr F a cA hcABase
  let ιB := undercategoryCoprodInr F b cB hcBBase
  have hva_μ : IsKappaCompactObject.{u + 1, u, u} μ v_a :=
    isKappaCompactObject_undercategory_coprod hPCol F a ha cA hcABase hcACol
  have hvb_μ : IsKappaCompactObject.{u + 1, u, u} μ v_b :=
    isKappaCompactObject_undercategory_coprod hPCol F b hb cB hcBBase hcBCol
  have hcop_τ {x : P _⦋0⦌} (hx : IsKappaCompactObject.{u + 1, u, u} τ x)
      (cX : simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ⟶ P)
      (hcXBase : simplicialRightConeDiagram.app _ ≫ cX =
        coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const x))
      (hcXCol : IsColimitDiagram cX) :
      IsKappaCompactObject.{u + 1, u, u} τ
        (π.app (op ⦋0⦌) (undercategoryCoprodVertex F x cX hcXBase)) := by
    rw [undercategoryCoprodVertex_proj]
    have hApex : SSet.yonedaEquiv (simplicialJoinInr ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) Δ[0] ≫ cX) =
        colimitConeApex cX := rfl
    rw [hApex]
    refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hPτ
      (hasCardinalLT_N_coprod_point hτ) cX hcXCol ?_
    intro z
    rw [hcXBase]
    rcases coprod_point_vertex_cases z with rfl | rfl
    · have hval : (coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const x)).app (op ⦋0⦌)
          ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))) = F := by
        change (coprod.inl ≫ coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const x)).app
          (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) = F
        rw [coprod.inl_desc, ← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const]
      change IsKappaCompactObject.{u + 1, u, u} τ
        ((coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const x)).app (op ⦋0⦌)
          ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))))
      rw [hval]; exact hF
    · have hval : (coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const x)).app (op ⦋0⦌)
          ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))) = x := by
        change (coprod.inr ≫ coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const x)).app
          (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) = x
        rw [coprod.inr_desc, ← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const]
      change IsKappaCompactObject.{u + 1, u, u} τ
        ((coprod.desc (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P) (SSet.const x)).app (op ⦋0⦌)
          ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]).app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))))
      rw [hval]; exact hx
  have hFa_τ : IsKappaCompactObject.{u + 1, u, u} τ (π.app (op ⦋0⦌) v_a) :=
    hcop_τ (isKappaCompactObject_of_le_local hτ hμτ ha) cA hcABase hcACol
  have hFb_τ : IsKappaCompactObject.{u + 1, u, u} τ (π.app (op ⦋0⦌) v_b) :=
    hcop_τ (isKappaCompactObject_of_le_local hτ hμτ hb) cB hcBBase hcBCol
  -- Step 3: Extract squares `sqF` and `sqA` from `uncurry qArr`.
  let sideLeg (side : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) :
      (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (side ×ₘ 𝟙 Δ[0])
  let sqF : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ P :=
    ((Δ[1] : SSet.{u + 1}) ◁ sideLeg coprod.inl) ≫ uncurry qArr
  let sqA : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ P :=
    ((Δ[1] : SSet.{u + 1}) ◁ sideLeg coprod.inr) ≫ uncurry qArr
  have hSq_hor0 (side : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) :
      arrowSquareHorizontal 0 ≫ ((Δ[1] : SSet.{u + 1}) ◁ sideLeg side) ≫ uncurry qArr =
        edgeOfArrowVertex (SSet.yonedaEquiv (side ≫ dArr)) := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ sideLeg side =
        side ≫ simplicialRightConeDiagram.app _ := by
      dsimp only [sideLeg]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInl Δ[0] Δ[0] := by
        apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
      rw [← Category.assoc, h1, simplicialJoinInl_naturality]; rfl
    have hLift : arrowSquareHorizontal.{u + 1} 0 ≫ ((Δ[1] : SSet.{u + 1}) ◁ sideLeg side) =
        lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ (side ≫ simplicialRightConeDiagram.app _)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [arrowSquareHorizontal]
      · simp only [arrowSquareHorizontal, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        have hc0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ stdSimplex.δ (1 : Fin 2) := by
          rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [hc0, Category.assoc, h0]
    rw [← Category.assoc, hLift, Category.assoc, ← uncurry_natural_left]
    dsimp only [edgeOfArrowVertex]
    congr 2
    rw [Category.assoc]
    change side ≫ simplicialRightConeDiagram.app ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) ≫ qArr = _
    rw [hqArrBase, Equiv.symm_apply_apply]
  have hSq_hor1 (side : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) :
      arrowSquareHorizontal 1 ≫ ((Δ[1] : SSet.{u + 1}) ◁ sideLeg side) ≫ uncurry qArr = eCop := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ sideLeg side =
        simplicialRightConePoint.app _ := by
      dsimp only [sideLeg]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInr Δ[0] Δ[0] := by
        apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
      rw [← Category.assoc, h0, simplicialJoinInr_naturality, Category.id_comp]; rfl
    have hLift : arrowSquareHorizontal.{u + 1} 1 ≫ ((Δ[1] : SSet.{u + 1}) ◁ sideLeg side) =
        lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ simplicialRightConePoint.app _) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [arrowSquareHorizontal]
      · simp only [arrowSquareHorizontal, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        have hc1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ stdSimplex.δ (0 : Fin 2) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [hc1, Category.assoc, h1]
    rw [← Category.assoc, hLift, Category.assoc, ← uncurry_natural_left]
    dsimp only [eCop, edgeOfArrowVertex, simplicialRightConeVertex]
    congr 2
    rw [← SSet.yonedaEquiv_comp]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have hSq_ver (side : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) (i : Fin 2) :
      arrowSquareVertical i ≫ ((Δ[1] : SSet.{u + 1}) ◁ sideLeg side) ≫ uncurry qArr =
        sideLeg side ≫ qArr ≫ arrowEndpoint P i := by
    rw [← Category.assoc]
    have hL : arrowSquareVertical.{u + 1} i ≫ ((Δ[1] : SSet.{u + 1}) ◁ sideLeg side) =
        sideLeg side ≫ leftCylinderEndpoint i _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [arrowSquareVertical, leftCylinderEndpoint, SSet.comp_const]
      · simp [arrowSquareVertical, leftCylinderEndpoint]
    rw [hL, Category.assoc]
    conv_rhs => rw [← curry_uncurry qArr, curry_arrowEndpoint]
  have hSqF_hor0 : arrowSquareHorizontal 0 ≫ sqF = SSet.const F := by
    rw [hSq_hor0 coprod.inl, coprod.inl_desc]
    dsimp only [edgeOfArrowVertex, vIdF]
    rw [Equiv.symm_apply_apply, uncurry_curry, lift_snd_assoc, SSet.comp_const]
  have hSqF_hor1 : arrowSquareHorizontal 1 ≫ sqF = eCop := hSq_hor1 coprod.inl
  have hSqF_ver0 : arrowSquareVertical 0 ≫ sqF = undercategoryEdge v_a := by
    rw [hSq_ver coprod.inl 0]
    dsimp only [v_a, undercategoryCoprodVertex, undercategoryEdge, sideLeg, cA]
    rw [Equiv.apply_symm_apply, Category.assoc]; rfl
  have hSqF_ver1 : arrowSquareVertical 1 ≫ sqF = undercategoryEdge v_b := by
    rw [hSq_ver coprod.inl 1]
    dsimp only [v_b, undercategoryCoprodVertex, undercategoryEdge, sideLeg, cB]
    rw [Equiv.apply_symm_apply, Category.assoc]; rfl
  have hSqA_hor0 : arrowSquareHorizontal 0 ≫ sqA = SSet.yonedaEquiv.symm t.edge := by
    rw [hSq_hor0 coprod.inr, coprod.inr_desc]
    dsimp only [edgeOfArrowVertex, vT]
    rw [Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]
  have hSqA_hor1 : arrowSquareHorizontal 1 ≫ sqA = eCop := hSq_hor1 coprod.inr
  have hSqA_ver0 : arrowSquareVertical 0 ≫ sqA = SSet.yonedaEquiv.symm ιA.edge := by
    rw [hSq_ver coprod.inr 0]
    change sideLeg coprod.inr ≫ cA = SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ cA))
    rw [Equiv.symm_apply_apply, Category.assoc]
  have hSqA_ver1 : arrowSquareVertical 1 ≫ sqA = SSet.yonedaEquiv.symm ιB.edge := by
    rw [hSq_ver coprod.inr 1]
    change sideLeg coprod.inr ≫ cB = SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⨿ Δ[0]) ×ₘ 𝟙 Δ[0]) ≫ cB))
    rw [Equiv.symm_apply_apply, Category.assoc]
  -- Step 4: Build `e_t : v_a ⟶ v_b'` in `U` with `e_t ≫ π = eCop` and `v_b' ≅ v_b` in `U`.
  let t0 : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let t1 : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  let diag : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 Δ[1]) (𝟙 Δ[1])
  have ht1_d2 : stdSimplex.δ (2 : Fin 3) ≫ t1 = arrowSquareVertical 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [t1, arrowSquareVertical, Category.assoc, lift_fst]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · simp only [t1, arrowSquareVertical, Category.assoc, lift_snd]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have ht1_d0 : stdSimplex.δ (0 : Fin 3) ≫ t1 = arrowSquareHorizontal 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [t1, arrowSquareHorizontal, Category.assoc, lift_fst]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · simp only [t1, arrowSquareHorizontal, Category.assoc, lift_snd]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have ht1_d1 : stdSimplex.δ (1 : Fin 3) ≫ t1 = diag := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [t1, diag, Category.assoc, lift_fst]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · simp only [t1, diag, Category.assoc, lift_snd]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have ht0_d2 : stdSimplex.δ (2 : Fin 3) ≫ t0 = arrowSquareHorizontal 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [t0, arrowSquareHorizontal, Category.assoc, lift_fst]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · simp only [t0, arrowSquareHorizontal, Category.assoc, lift_snd]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have ht0_d0 : stdSimplex.δ (0 : Fin 3) ≫ t0 = arrowSquareVertical 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [t0, arrowSquareVertical, Category.assoc, lift_fst]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · simp only [t0, arrowSquareVertical, Category.assoc, lift_snd]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have ht0_d1 : stdSimplex.δ (1 : Fin 3) ≫ t0 = diag := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [t0, diag, Category.assoc, lift_fst]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · simp only [t0, diag, Category.assoc, lift_snd]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have ht1_init : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ (t1 ≫ sqF) = SSet.const F := by
    rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), ht1_d2, hSqF_ver0,
      LocalEquivalences.undercategoryEdge_source]
  let eTMap : (Δ[1] : SSet.{u + 1}) ⟶ U := undercategoryEdgeOfTriangle F (t1 ≫ sqF) ht1_init
  let v_b' : U _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eTMap)
  have heTMap_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eTMap) = v_a := by
    apply undercategoryEdge_injective F
    rw [undercategoryEdgeOfTriangle_src, ← Category.assoc, ht1_d2, hSqF_ver0]
  have heTMap_proj : eTMap ≫ π = eCop := by
    rw [undercategoryEdgeOfTriangle_proj, ← Category.assoc, ht1_d0, hSqF_hor1]
  have hvb'_edge : undercategoryEdge v_b' = diag ≫ sqF := by
    dsimp only [v_b']
    rw [undercategoryEdgeOfTriangle_tgt, ← Category.assoc, ht1_d1]
  have hvb'_proj : π.app (op ⦋0⦌) v_b' = π.app (op ⦋0⦌) v_b := by
    rw [← undercategoryEdge_tgt_eq_proj F v_b', ← undercategoryEdge_tgt_eq_proj F v_b,
      hvb'_edge, ← hSqF_ver1, ← Category.assoc, ← Category.assoc]
    have hD : stdSimplex.δ (0 : Fin 2) ≫ diag = stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [diag, arrowSquareVertical]
        rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst,
          stdSimplex.δ_zero_eq_const, SSet.comp_const]
      · dsimp only [diag, arrowSquareVertical]
        rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
    rw [hD, Category.assoc, Category.assoc]
  -- Show `v_b' ≅ v_b` in `U.HomotopyCategory`, hence `v_b' ∈ U^μ`.
  have hvb'_μ : IsKappaCompactObject.{u + 1, u, u} μ v_b' := by
    let Fb := π.app (op ⦋0⦌) v_b
    let eVb : Edge F Fb := Edge.mk (SSet.yonedaEquiv (undercategoryEdge v_b))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, LocalEquivalences.undercategoryEdge_source,
        SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; exact undercategoryEdge_tgt_eq_proj F v_b)
    let eVb' : Edge F Fb := Edge.mk (SSet.yonedaEquiv (undercategoryEdge v_b'))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, LocalEquivalences.undercategoryEdge_source,
        SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rw [undercategoryEdge_tgt_eq_proj F v_b', hvb'_proj])
    have hComp0 : Edge.CompStruct (Edge.id F) eVb eVb' :=
      Edge.CompStruct.mk (SSet.yonedaEquiv (t0 ≫ sqF))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ht0_d2, hSqF_hor0]
          exact yonedaEquiv_const_one F)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ht0_d0, hSqF_ver1]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ht0_d1, ← hvb'_edge]; rfl)
    have hHomEq : HomotopyCategory.homMk eVb ≫ HomotopyCategory.homMk (Edge.id Fb) =
        HomotopyCategory.homMk eVb' := by
      have h1 := HomotopyCategory.homMk_comp_homMk hComp0
      rw [HomotopyCategory.homMk_id, Category.id_comp] at h1
      rw [HomotopyCategory.homMk_id, Category.comp_id, h1]
    obtain ⟨hIsoTri⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hHomEq
    let σIso : (Δ[2] : SSet.{u + 1}) ⟶ P := SSet.yonedaEquiv.symm hIsoTri.simplex
    have hσIso_d2 : stdSimplex.δ (2 : Fin 3) ≫ σIso = undercategoryEdge v_b := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hIsoTri.d₂]; rfl
    have hσIso_d1 : stdSimplex.δ (1 : Fin 3) ≫ σIso = undercategoryEdge v_b' := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hIsoTri.d₁]; rfl
    have hσIso_d0 : stdSimplex.δ (0 : Fin 3) ≫ σIso = SSet.const Fb := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hIsoTri.d₀]
      exact (yonedaEquiv_const_one Fb).symm
    have hσIso_init : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σIso = SSet.const F := by
      rw [hσIso_d2, LocalEquivalences.undercategoryEdge_source]
    let αMap : (Δ[1] : SSet.{u + 1}) ⟶ U := undercategoryEdgeOfTriangle F σIso hσIso_init
    let α : Edge v_b v_b' := Edge.mk (SSet.yonedaEquiv αMap)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply undercategoryEdge_injective F
        rw [undercategoryEdgeOfTriangle_src, hσIso_d2])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply undercategoryEdge_injective F
        rw [undercategoryEdgeOfTriangle_tgt, hσIso_d1])
    have hαProj : HomotopyCategory.homMk (α.map π) =
        eqToHom (congrArg HomotopyCategory.mk hvb'_proj.symm) := by
      have hEdge : (α.map π).edge = (Edge.id Fb).edge := by
        change π.app (op ⦋1⦌) (SSet.yonedaEquiv αMap) = _
        rw [← SSet.yonedaEquiv_comp, undercategoryEdgeOfTriangle_proj, hσIso_d0]
        exact yonedaEquiv_const_one Fb
      have hEq : α.map π = (Edge.id Fb).ofEq rfl hvb'_proj.symm := Edge.ext hEdge
      rw [hEq]
      have hGen : ∀ (y : P _⦋0⦌) (hy : Fb = y),
          HomotopyCategory.homMk ((Edge.id Fb).ofEq rfl hy) =
            eqToHom (congrArg HomotopyCategory.mk hy) := by
        rintro _ rfl; exact HomotopyCategory.homMk_id Fb
      exact hGen (π.app (op ⦋0⦌) v_b') hvb'_proj.symm
    have hαIso : IsIso (HomotopyCategory.homMk α) :=
      isIso_homMk_of_isLeftFibration π (isLeftFibration_simplicialUndercategoryProjection pF) α
        (by rw [hαProj]; infer_instance)
    let iso := asIso (HomotopyCategory.homMk α)
    exact IsKappaCompactObject.of_retract ⟨iso.inv, iso.hom, iso.inv_hom_id⟩ hvb_μ
  -- Step 5: Get `e_u : v_a ⟶ v` in `U` lifting `u : a ⟶ π v`.
  obtain ⟨eU, heU⟩ := exists_undercategory_coprod_desc F a cA hcABase hcACol v u
  let eUMap : (Δ[1] : SSet.{u + 1}) ⟶ U := SSet.yonedaEquiv.symm eU.edge
  have hSpanEq : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ eTMap =
      stdSimplex.δ (1 : Fin 2) ≫ eUMap := by
    apply SSet.yonedaEquiv.injective
    rw [heTMap_src, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, eU.src_eq]
  -- Step 6: Form the pushout square `s : Δ[1] ⊗ Δ[1] ⟶ U` of `(eTMap, eUMap)` in `U`.
  obtain ⟨s, hsPush, hsHor0, hsVer0⟩ := SaturatedPushoutSquares.exists_isPushoutSquare
    (fun d ↦ hUCol d) eTMap eUMap hSpanEq
  let v' : U _⦋0⦌ := s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  have hs00 : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) = v_a := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal 0 ≫ s = SSet.const v_a := by
      rw [hsHor0]; apply SSet.yonedaEquiv.injective; rw [heTMap_src, SSet.yonedaEquiv_const]
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 0 =
        SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
    rw [← Category.assoc, h2, SSet.const_comp] at h1
    have h3 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
  have hs10 : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) = v_b' := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal 0 ≫ s = SSet.const v_b' := by
      rw [hsHor0]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 0 =
        SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
    rw [← Category.assoc, h2, SSet.const_comp] at h1
    have h3 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
  have hs01 : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) = v := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 0 ≫ s = SSet.const v := by
      rw [hsVer0]; apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, eU.tgt_eq, SSet.yonedaEquiv_const]
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical.{u + 1} 0 =
        SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
    rw [← Category.assoc, h2, SSet.const_comp] at h1
    have h3 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3
  let e : Edge v v' := Edge.mk (SSet.yonedaEquiv (arrowSquareHorizontal 1 ≫ s))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 1 =
          SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
      rw [this, SSet.const_comp, SSet.yonedaEquiv_const, hs01])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 1 =
          SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
      rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
  let e' : Edge v_b' v' := Edge.mk (SSet.yonedaEquiv (arrowSquareVertical 1 ≫ s))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareVertical.{u + 1} 1 =
          SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
      rw [this, SSet.const_comp, SSet.yonedaEquiv_const, hs10])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical.{u + 1} 1 =
          SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
      rw [this, SSet.const_comp, SSet.yonedaEquiv_const])
  -- Step 7: `s ≫ π` is a pushout square in `P`, so `e ≫ π ∈ S` and `v' ∈ S`, `v' ∈ U^μ`, `π v' ∈ P^τ`.
  have hsPiPush : IsPushoutSquare (s ≫ π) := by
    rw [IsPushoutSquare] at hsPush ⊢
    rw [← Category.assoc]
    exact (isColimitDiagram_iff_comp_of_isLeftFibration π
      (isLeftFibration_simplicialUndercategoryProjection pF) isWeaklyContractible_horn₂₀ _).1 hsPush
  have hePi_mem : arrowSquareHorizontal 1 ≫ s ≫ π ∈ S := by
    refine SaturatedPushoutSquares.right_mem_of_isPushoutSquare hS hsPiPush ?_
    rw [← Category.assoc, hsHor0, heTMap_proj]
    exact heCop_mem
  have hv'_S : undercategoryEdge v' ∈ S := by
    obtain ⟨hd2, hd0, hd1⟩ := triangle_of_undercategoryEdge F (arrowSquareHorizontal 1 ≫ s)
    have hSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal 1 ≫ s) = v := by
      rw [stdSimplex.yonedaEquiv_δ_comp]; exact e.src_eq
    have hTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal 1 ≫ s) = v' := by
      rw [stdSimplex.yonedaEquiv_δ_comp]; exact e.tgt_eq
    rw [hSrc] at hd2
    rw [hTgt] at hd1
    rw [← hd1]
    exact (hSClass.twoOfThree _).1 (hd2.symm ▸ hvS) (hd0.symm ▸ (Category.assoc _ s π ▸ hePi_mem))
  have hHornVert (x : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌) :
      (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌) x = v_a ∨
      (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌) x = v_b' ∨
      (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌) x = v := by
    have hSub : x.val = stdSimplex.obj₀Equiv.symm 0 ∨
        x.val = stdSimplex.obj₀Equiv.symm 1 ∨ x.val = stdSimplex.obj₀Equiv.symm 2 := by
      obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective x.val
      fin_cases k
      · left; exact hk.symm
      · right; left; exact hk.symm
      · right; right; exact hk.symm
    have hSq : (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom).app (op ⦋0⦌) x =
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) ∨
      (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom).app (op ⦋0⦌) x =
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) ∨
      (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom).app (op ⦋0⦌) x =
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
      have hN (y : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌) :=
        congrArg (fun f ↦ f.app (op ⦋0⦌) y) horn20RightConeIsoSquare_hom_inl.{u + 1}
      have hInj : Function.Injective (squareIsoNerve.{u + 1}.hom.app (op ⦋0⦌)) :=
        (CategoryTheory.mono_iff_injective _).1 inferInstance
      rcases hSub with h0 | h1 | h2
      · left; apply hInj
        have hEq : x = ⟨stdSimplex.obj₀Equiv.symm 0, h0 ▸ x.property⟩ := Subtype.ext h0
        rw [hEq]
        exact (hN ⟨stdSimplex.obj₀Equiv.symm 0, h0 ▸ x.property⟩).trans
          (by apply ComposableArrows.ext₀; rfl)
      · right; left; apply hInj
        have hEq : x = ⟨stdSimplex.obj₀Equiv.symm 1, h1 ▸ x.property⟩ := Subtype.ext h1
        rw [hEq]
        exact (hN ⟨stdSimplex.obj₀Equiv.symm 1, h1 ▸ x.property⟩).trans
          (by apply ComposableArrows.ext₀; rfl)
      · right; right; apply hInj
        have hEq : x = ⟨stdSimplex.obj₀Equiv.symm 2, h2 ▸ x.property⟩ := Subtype.ext h2
        rw [hEq]
        exact (hN ⟨stdSimplex.obj₀Equiv.symm 2, h2 ▸ x.property⟩).trans
          (by apply ComposableArrows.ext₀; rfl)
    have hApp : (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌) x =
        s.app (op ⦋0⦌) ((simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
          horn20RightConeIsoSquare.hom).app (op ⦋0⦌) x) := by
      rw [← Category.assoc]; rfl
    rw [hApp]
    rcases hSq with h | h | h
    · left; rw [h, hs00]
    · right; left; rw [h, hs10]
    · right; right; rw [h, hs01]
  have hConeApex (q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ U) :
      SSet.yonedaEquiv (simplicialRightConePoint.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom ≫ q) =
      q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
    rw [← Category.assoc]
    change SSet.yonedaEquiv
      ((simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) Δ[0] ≫ horn20RightConeIsoSquare.hom) ≫ q) = _
    rw [SaturatedPushoutSquares.inr_horn20RightConeIsoSquare, SSet.const_comp,
      SSet.yonedaEquiv_const]
  have hv'_μ : IsKappaCompactObject.{u + 1, u, u} μ v' := by
    rw [show v' = SSet.yonedaEquiv (simplicialRightConePoint.app (Λ[2, 0] : SSet.{u + 1}) ≫
      horn20RightConeIsoSquare.hom ≫ s) from (hConeApex s).symm]
    refine IsColimitDiagram.isKappaCompactObject_pushout hUμ hsPush fun x ↦ ?_
    rcases hHornVert x with h | h | h
    · rw [h]; exact hva_μ
    · rw [h]; exact hvb'_μ
    · rw [h]; exact hvμ
  have hv'_τ : IsKappaCompactObject.{u + 1, u, u} τ (π.app (op ⦋0⦌) v') := by
    have hApexP : π.app (op ⦋0⦌) v' =
        SSet.yonedaEquiv (simplicialRightConePoint.app (Λ[2, 0] : SSet.{u + 1}) ≫
          horn20RightConeIsoSquare.hom ≫ (s ≫ π)) := by
      rw [← Category.assoc, ← Category.assoc]
      change π.app (op ⦋0⦌) v' = SSet.yonedaEquiv
        ((simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) Δ[0] ≫ horn20RightConeIsoSquare.hom) ≫ s ≫ π)
      rw [SaturatedPushoutSquares.inr_horn20RightConeIsoSquare, SSet.const_comp,
        SSet.yonedaEquiv_const]
      rfl
    rw [hApexP]
    refine IsColimitDiagram.isKappaCompactObject_pushout hPτ hsPiPush fun x ↦ ?_
    have hComp : (simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom ≫ (s ≫ π)).app (op ⦋0⦌) x =
        π.app (op ⦋0⦌) ((simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫
          horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌) x) := by
      simp
    rw [hComp]
    rcases hHornVert x with h | h | h
    · rw [h]; exact hFa_τ
    · rw [h, hvb'_proj]; exact hFb_τ
    · rw [h]; exact hvτ
  -- Step 8: Build `w : Edge b (π v')` representing `ιB ≫ π(e')` and verify `t ≫ w = u ≫ π(e)`.
  let e'Pi : Edge (π.app (op ⦋0⦌) v_b) (π.app (op ⦋0⦌) v') :=
    (e'.map π).ofEq hvb'_proj rfl
  obtain ⟨w, hw⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk ιB ≫ HomotopyCategory.homMk e'Pi)
  refine ⟨v', e, w, hv'_S, hv'_μ, hv'_τ, ?_⟩
  rw [hw, ← Category.assoc]
  -- `homMk t ≫ homMk ιB = homMk ιA ≫ homMk eCopEdge` from `sqA`.
  have hSqAComm := square_homMk_comm sqA
  -- `homMk eCopEdge ≫ homMk e'Pi = homMk (eU.map π) ≫ homMk (e.map π)` from `s ≫ π`.
  have hSqSPiComm := square_homMk_comm (s ≫ π)
  -- Identify the edges of `sqA` and `s ≫ π`.
  have hSqA_00 : sqA.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) = a := by
    have h1 := congrArg (fun f ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) hSqA_hor0
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 0 =
        SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
    rw [← Category.assoc, h2, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.src_eq] at h1
    exact h1
  have hSqA_10 : sqA.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) = b := by
    have h1 := congrArg (fun f ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) hSqA_hor0
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 0 =
        SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
    rw [← Category.assoc, h2, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.tgt_eq] at h1
    exact h1
  have hSqA_01 : sqA.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
      π.app (op ⦋0⦌) v_a := by
    have h1 := congrArg (fun f ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) hSqA_ver0
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical.{u + 1} 0 =
        SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
    rw [← Category.assoc, h2, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ιA.tgt_eq] at h1
    exact h1
  have hSqA_11 : sqA.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
      π.app (op ⦋0⦌) v_b := by
    have h1 := congrArg (fun f ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)) hSqA_ver1
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical.{u + 1} 1 =
        SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
    rw [← Category.assoc, h2, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ιB.tgt_eq] at h1
    exact h1
  let eCopEdge : Edge (π.app (op ⦋0⦌) v_a) (π.app (op ⦋0⦌) v_b) :=
    Edge.mk (SSet.yonedaEquiv eCop)
      (by
        rw [← hSqA_hor1, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 1 =
            SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
          rw [stdSimplex.δ_one_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const, hSqA_01])
      (by
        rw [← hSqA_hor1, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have : stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal.{u + 1} 1 =
            SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]; rfl
        rw [this, SSet.const_comp, SSet.yonedaEquiv_const, hSqA_11])
  have h1 : HomotopyCategory.homMk t ≫ HomotopyCategory.homMk ιB =
      HomotopyCategory.homMk ιA ≫ HomotopyCategory.homMk eCopEdge := by
    have hEq {x₁ x₂ y₁ y₂ : P _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (f₁ : Edge x₁ y₁) (f₂ : Edge x₂ y₂) (hf : f₁.edge = f₂.edge) :
        HomotopyCategory.homMk f₁ =
          eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk f₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
      subst hx hy
      have : f₁ = f₂ := Edge.ext hf
      subst this; simp
    dsimp only at hSqAComm
    rw [hEq hSqA_00 hSqA_10 _ t (by
        change SSet.yonedaEquiv (arrowSquareHorizontal 0 ≫ sqA) = t.edge
        rw [hSqA_hor0, Equiv.apply_symm_apply]),
      hEq hSqA_10 hSqA_11 _ ιB (by
        change SSet.yonedaEquiv (arrowSquareVertical 1 ≫ sqA) = ιB.edge
        rw [hSqA_ver1, Equiv.apply_symm_apply]),
      hEq hSqA_00 hSqA_01 _ ιA (by
        change SSet.yonedaEquiv (arrowSquareVertical 0 ≫ sqA) = ιA.edge
        rw [hSqA_ver0, Equiv.apply_symm_apply]),
      hEq hSqA_01 hSqA_11 _ eCopEdge (by
        change SSet.yonedaEquiv (arrowSquareHorizontal 1 ≫ sqA) = SSet.yonedaEquiv eCop
        rw [hSqA_hor1])] at hSqAComm
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hSqAComm
    exact (cancel_epi (eqToHom (congrArg HomotopyCategory.mk hSqA_00))).1
      ((cancel_mono (eqToHom (congrArg HomotopyCategory.mk hSqA_11.symm))).1 (by
        simpa [Category.assoc] using hSqAComm))
  have h2 : HomotopyCategory.homMk eCopEdge ≫ HomotopyCategory.homMk e'Pi =
      HomotopyCategory.homMk (eU.map π) ≫ HomotopyCategory.homMk (e.map π) := by
    have hEq {x₁ x₂ y₁ y₂ : P _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (f₁ : Edge x₁ y₁) (f₂ : Edge x₂ y₂) (hf : f₁.edge = f₂.edge) :
        HomotopyCategory.homMk f₁ =
          eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk f₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
      subst hx hy
      have : f₁ = f₂ := Edge.ext hf
      subst this; simp
    have hS00 : (s ≫ π).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) =
        π.app (op ⦋0⦌) v_a := congrArg (π.app (op ⦋0⦌)) hs00
    have hS10 : (s ≫ π).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
        π.app (op ⦋0⦌) v_b := (congrArg (π.app (op ⦋0⦌)) hs10).trans hvb'_proj
    have hS01 : (s ≫ π).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
        π.app (op ⦋0⦌) v := congrArg (π.app (op ⦋0⦌)) hs01
    have hS11 : (s ≫ π).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
        π.app (op ⦋0⦌) v' := rfl
    dsimp only at hSqSPiComm
    rw [hEq hS00 hS10 _ eCopEdge (by
        change SSet.yonedaEquiv (arrowSquareHorizontal 0 ≫ s ≫ π) = SSet.yonedaEquiv eCop
        rw [← Category.assoc, hsHor0, heTMap_proj]),
      hEq hS10 hS11 _ e'Pi (by
        change SSet.yonedaEquiv (arrowSquareVertical 1 ≫ s ≫ π) =
          π.app (op ⦋1⦌) (SSet.yonedaEquiv (arrowSquareVertical 1 ≫ s))
        rw [← Category.assoc, SSet.yonedaEquiv_comp]),
      hEq hS00 hS01 _ (eU.map π) (by
        change SSet.yonedaEquiv (arrowSquareVertical 0 ≫ s ≫ π) = π.app (op ⦋1⦌) eU.edge
        rw [← Category.assoc, hsVer0, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]),
      hEq hS01 hS11 _ (e.map π) (by
        change SSet.yonedaEquiv (arrowSquareHorizontal 1 ≫ s ≫ π) =
          π.app (op ⦋1⦌) (SSet.yonedaEquiv (arrowSquareHorizontal 1 ≫ s))
        rw [← Category.assoc, SSet.yonedaEquiv_comp])] at hSqSPiComm
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id] at hSqSPiComm
    exact (cancel_epi (eqToHom (congrArg HomotopyCategory.mk hS00))).1 (by
      simpa [Category.assoc] using hSqSPiComm)
  rw [h1, Category.assoc, h2, ← Category.assoc, heU]

/-! ### Section 2: Filtered `τ`-compact approximation of `F ⟶ R(L(F))` -/

private theorem small_of_hasCardinalLT_nondegenerate {X : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hX : HasCardinalLT X.N κ) :
    FunctorToTypes.Small.{u} X := by
  have hN : Small.{u} X.N := hX.small
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let _ : Small.{u} (Σ s : X.N, (⦋n⦌ ⟶ ⦋s.dim⦌)) := small_sigma _
    apply small_of_surjective
      (f := fun pair : Σ s : X.N, (⦋n⦌ ⟶ ⦋s.dim⦌) ↦ X.map pair.2.op pair.1.simplex)
    intro x
    obtain ⟨m, f, _, ⟨a, ha⟩, hfx⟩ := X.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk a ha, f⟩, hfx.symm⟩

private theorem hasCardinalLT_point {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasCardinalLT (Δ[0] : SSet.{u + 1}).N κ := by
  have hfin : IsKappaSmall (Δ[0] : SSet.{u + 1}) Cardinal.aleph0.{u} :=
    (isKappaSmall_aleph0_iff (Δ[0] : SSet.{u + 1})).2 inferInstance
  exact hfin.of_le hκ.aleph0_le

private theorem simplicialRightConePoint_comp_map {A B : SSet.{u + 1}} (f : A ⟶ B) :
    simplicialRightConePoint.app A ≫ simplicialRightConeFunctor.map f =
      simplicialRightConePoint.app B :=
  (simplicialRightConePoint.naturality f).symm.trans (Category.id_comp _)

private theorem coneLeg_comp_homMk {D X : SSet.{u + 1}} [X.Quasicategory]
    (q : simplicialRightCone D ⟶ X) {d₁ d₂ : D _⦋0⦌} (k : Edge d₁ d₂) :
    let eBase : Edge ((simplicialRightConeDiagram.app D ≫ q).app (op ⦋0⦌) d₁)
        ((simplicialRightConeDiagram.app D ≫ q).app (op ⦋0⦌) d₂) :=
      k.map (simplicialRightConeDiagram.app D ≫ q)
    let apex := q.app (op ⦋0⦌) (simplicialRightConeVertex D)
    let leg (d : D _⦋0⦌) : Edge ((simplicialRightConeDiagram.app D ≫ q).app (op ⦋0⦌) d) apex :=
      Edge.mk (SSet.yonedaEquiv
        ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const d) ≫ q))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
              simplicialRightConeDiagram.app Δ[0] := by
            apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
          rw [h1, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
          change SSet.yonedaEquiv (SSet.const d ≫ simplicialRightConeDiagram.app D ≫ q) = _
          rw [SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
              simplicialRightConePoint.app Δ[0] := by
            apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
          rw [h0, ← Category.assoc, simplicialRightConePoint_comp_map]
          dsimp only [apex, simplicialRightConeVertex]
          rw [← SSet.yonedaEquiv_comp])
    HomotopyCategory.homMk eBase ≫ HomotopyCategory.homMk (leg d₂) =
      HomotopyCategory.homMk (leg d₁) := by
  intro eBase apex leg
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ X :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm k.edge) ≫ q
  have hTri : Edge.CompStruct eBase (leg d₂) (leg d₁) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
            simplicialRightConeDiagram.app Δ[1] := by
          apply (Iso.comp_inv_eq _).2
          change stdSimplex.δ (2 : Fin 3) = simplicialJoinInl Δ[1] Δ[0] ≫ (simplicialJoinStdIso 1 0).hom
          rw [simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        dsimp only [σ]
        rw [← Category.assoc, hδ2, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
          Category.assoc]
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm k.edge ≫
          simplicialRightConeDiagram.app D ≫ q) = _
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
            (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
              simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
          apply (Iso.comp_inv_eq _).2
          rw [Category.assoc]
          apply (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 1} 0 0)).2
          have hNat := simplicialJoinStdIso_naturality.{u + 1}
            (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
          rw [CategoryTheory.Functor.map_id] at hNat
          change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) =
            simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
              (simplicialJoinStdIso 1 0).hom
          rw [hNat]
          congr 1
          exact congrArg stdSimplex.map (by
            ext i; fin_cases i
            · exact congrArg Fin.val (joinPointMap_castSucc (SimplexCategory.δ (0 : Fin 2)) 0).symm
            · exact congrArg Fin.val (joinPointMap_last (SimplexCategory.δ (0 : Fin 2))).symm)
        dsimp only [σ, leg]
        rw [← Category.assoc, hδ0, Category.assoc, ← Category.assoc _ _ q]
        have hM : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
            simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm k.edge) =
            simplicialRightConeFunctor.map (SSet.const d₂) := by
          change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫
            simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k.edge ×ₘ 𝟙 Δ[0]) = _
          rw [← simplicialJoinBifunctor.map_comp]
          congr 1; apply Prod.ext
          · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm k.edge = SSet.const d₂
            apply SSet.yonedaEquiv.injective
            rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, k.tgt_eq,
              SSet.yonedaEquiv_const]
          · exact Category.id_comp _
        rw [hM]; rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
            (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
              simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
          apply (Iso.comp_inv_eq _).2
          rw [Category.assoc]
          apply (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 1} 0 0)).2
          have hNat := simplicialJoinStdIso_naturality.{u + 1}
            (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
          rw [CategoryTheory.Functor.map_id] at hNat
          change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) =
            simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
              (simplicialJoinStdIso 1 0).hom
          rw [hNat]
          congr 1
          exact congrArg stdSimplex.map (by
            ext i; fin_cases i
            · exact congrArg Fin.val (joinPointMap_castSucc (SimplexCategory.δ (1 : Fin 2)) 0).symm
            · exact congrArg Fin.val (joinPointMap_last (SimplexCategory.δ (1 : Fin 2))).symm)
        dsimp only [σ, leg]
        rw [← Category.assoc, hδ1, Category.assoc, ← Category.assoc _ _ q]
        have hM : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
            simplicialRightConeFunctor.map (SSet.yonedaEquiv.symm k.edge) =
            simplicialRightConeFunctor.map (SSet.const d₁) := by
          change simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫
            simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm k.edge ×ₘ 𝟙 Δ[0]) = _
          rw [← simplicialJoinBifunctor.map_comp]
          congr 1; apply Prod.ext
          · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm k.edge = SSet.const d₁
            apply SSet.yonedaEquiv.injective
            rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, k.src_eq,
              SSet.yonedaEquiv_const]
          · exact Category.id_comp _
        rw [hM]; rfl)
  exact HomotopyCategory.homMk_comp_homMk hTri

/-- If `qU : K▷ ⟶ P_{F/}` is a colimit cone on a `τ`-small shape `K` with `F ∈ P^τ` and every
base vertex projecting into `P^τ`, then the apex of `qU` also projects into `P^τ`. -/
private theorem isKappaCompactObject_undercategory_colimit_proj
    {P K : SSet.{u + 1}} [P.Quasicategory]
    {τ : Cardinal.{u}} (hPτ : HasSmallKappaFilteredColimits.{u + 1, u, u} P τ)
    (hK : HasCardinalLT K.N τ)
    (F : P _⦋0⦌) (hF : IsKappaCompactObject.{u + 1, u, u} τ F)
    (qU : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P))
    (hqUCol : IsColimitDiagram qU)
    (hVertτ : ∀ k : K _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌)
          ((simplicialRightConeDiagram.app K ≫ qU).app (op ⦋0⦌) k))) :
    IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialUndercategoryProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ P)).app (op ⦋0⦌)
        (colimitConeApex qU)) := by
  let pF : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const F
  let π := simplicialUndercategoryProjection pF
  let A := simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) K Δ[0]
  let qRaw : simplicialJoin (Δ[0] : SSet.{u + 1}) (simplicialJoin K Δ[0]) ⟶ P :=
    (simplicialUndercategoryHomEquiv pF (simplicialRightCone K) qU).val
  let qP : simplicialRightCone (simplicialJoin (Δ[0] : SSet.{u + 1}) K) ⟶ P := A.hom ≫ qRaw
  have hqPCol : IsColimitDiagram qP :=
    (isColimitDiagram_iff_isColimitDiagram_joinTranspose (p := pF) qU).1 hqUCol
  have hJoinSize : HasCardinalLT (simplicialJoin (Δ[0] : SSet.{u + 1}) K).N τ :=
    LeanFormalizations.Quasicategories.IsKappaSmall.join hPτ.isRegular.aleph0_le
      (hasCardinalLT_point hPτ.isRegular) hK
  have hInrApex : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) K) Δ[0] ≫ A.hom =
      simplicialJoinInr K Δ[0] ≫ simplicialJoinInr Δ[0] (simplicialJoin K Δ[0]) := by
    have hMapInr : simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ×ₘ 𝟙 Δ[0]) ≫ A.hom =
        simplicialJoinInr Δ[0] (simplicialJoin K Δ[0]) :=
      simplicialJoinMapInr_comp_associator (Δ[0] : SSet.{u + 1}) K Δ[0]
    rw [← hMapInr, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have hApexEq : colimitConeApex qP = π.app (op ⦋0⦌) (colimitConeApex qU) := by
    have h1 : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) K) Δ[0] ≫ qP =
        simplicialJoinInr K Δ[0] ≫ qU ≫ π := by
      dsimp only [qP]
      rw [← Category.assoc, hInrApex, Category.assoc]
      exact congrArg (simplicialJoinInr K Δ[0] ≫ ·)
        (simplicialUndercategoryProjection_homEquiv pF qU).symm
    have h2 := congrArg SSet.yonedaEquiv h1
    change colimitConeApex qP = SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ qU ≫ π) at h2
    rw [h2, ← Category.assoc, SSet.yonedaEquiv_comp]; rfl
  rw [← hApexEq]
  refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hPτ hJoinSize qP hqPCol ?_
  intro x
  have hAssocInl : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) K) Δ[0] ≫ A.hom =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ simplicialJoinInl K Δ[0]) :=
    simplicialJoinInl_comp_associator (Δ[0] : SSet.{u + 1}) K Δ[0]
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) K x with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) K ≫
        simplicialJoinInl (simplicialJoin Δ[0] K) Δ[0] ≫ qP = pF := by
      dsimp only [qP]
      rw [← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] K) Δ[0]), hAssocInl,
        ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      exact (simplicialUndercategoryHomEquiv pF (simplicialRightCone K) qU).property
    have hVal : (simplicialRightConeDiagram.app (simplicialJoin Δ[0] K) ≫ qP).app (op ⦋0⦌)
        ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌) y) = F := by
      have h1 := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ P ↦ m.app (op ⦋0⦌) y) hInl
      change (simplicialRightConeDiagram.app (simplicialJoin Δ[0] K) ≫ qP).app (op ⦋0⦌)
        ((simplicialJoinInl Δ[0] K).app (op ⦋0⦌) y) = pF.app (op ⦋0⦌) y at h1
      rw [h1]
      have hy : y = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      rw [hy, ← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const]
    rw [hVal]; exact hF
  · have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ≫
        simplicialJoinInl (simplicialJoin Δ[0] K) Δ[0] ≫ qP =
        simplicialJoinInl K Δ[0] ≫ qU ≫ π := by
      dsimp only [qP]
      rw [← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] K) Δ[0]), hAssocInl,
        ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      exact congrArg (simplicialJoinInl K Δ[0] ≫ ·)
        (simplicialUndercategoryProjection_homEquiv pF qU).symm
    have hVal : (simplicialRightConeDiagram.app (simplicialJoin Δ[0] K) ≫ qP).app (op ⦋0⦌)
        ((simplicialJoinInr Δ[0] K).app (op ⦋0⦌) k) =
        π.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ qU).app (op ⦋0⦌) k) := by
      have h1 := congrArg (fun m : K ⟶ P ↦ m.app (op ⦋0⦌) k) hInr
      exact h1
    rw [hVal]; exact hVertτ k

private theorem homMk_map_of_eq {A B : SSet.{u + 1}} [B.Quasicategory] {f g : A ⟶ B} (h : f = g)
    {x y : A _⦋0⦌} (k : Edge x y) :
    HomotopyCategory.homMk (k.map f) =
      eqToHom (congrArg (fun m : A ⟶ B ↦ HomotopyCategory.mk (m.app (op ⦋0⦌) x)) h) ≫
        HomotopyCategory.homMk (k.map g) ≫
        eqToHom (congrArg (fun m : A ⟶ B ↦ HomotopyCategory.mk (m.app (op ⦋0⦌) y)) h.symm) := by
  subst h; simp

set_option maxHeartbeats 600000 in
/-- **Claim 1 (Filtered `τ`-compact approximation of the localization `F ⟶ E`).**
Let `P` be a presentable quasicategory, `S₀` a small set of arrows in `P`, `S` its strongly
saturated closure, and `μ ≤ τ` regular cardinals such that every arrow in `S₀` has a family of
codiagonals in `S` whose endpoints are `μ`-compact in `P`. Then for every `τ`-compact object
`F ∈ P^τ`, there is a `u`-small `μ`-filtered colimit cone `q : D₀▷ ⟶ P` with apex `E` such that:
1. `E` is `S₀`-local (`LocalEquivalences.IsLocal S₀ E`),
2. there is an edge `F ⟶ E` in `S`,
3. every vertex `F_d` of `D₀` is `τ`-compact in `P` and its cone leg `F_d ⟶ E` belongs to `S`. -/
private theorem exists_filtered_local_approximation
    {P : SSet.{u + 1}} [P.Quasicategory]
    (hPPres : IsPresentableQuasicategory.{u, u + 1} P)
    (S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ P))
    {μ τ : Cardinal.{u}} (hμ : μ.IsRegular) (hτ : τ.IsRegular) (hμτ : μ ≤ τ)
    (hCod : ∀ f ∈ S₀, ∃ (a b : ℕ → P _⦋0⦌) (t : ∀ n, Edge (a n) (b n)),
      (∀ n, SSet.yonedaEquiv.symm (t n).edge ∈ stronglySaturatedClosure.{u + 1, u} S₀) ∧
      (∀ n, IsKappaCompactObject.{u + 1, u, u} μ (a n)) ∧
      (∀ n, IsKappaCompactObject.{u + 1, u, u} μ (b n)) ∧
      ∀ y, (∀ n (u : HomotopyCategory.mk (a n) ⟶ HomotopyCategory.mk y),
        ∃ v, HomotopyCategory.homMk (t n) ≫ v = u) →
          IsIso (LocalEquivalences.nativePrecomposition y f))
    (F : P _⦋0⦌) (hF : IsKappaCompactObject.{u + 1, u, u} τ F) :
    ∃ (D₀ : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} D₀) (_ : D₀.Quasicategory)
      (q : simplicialRightCone D₀ ⟶ P) (E : P _⦋0⦌) (eFE : (Δ[1] : SSet.{u + 1}) ⟶ P),
      IsKappaFiltered D₀ μ ∧
      IsColimitDiagram q ∧
      simplicialRightConePoint.app D₀ ≫ q = SSet.const E ∧
      stdSimplex.δ (1 : Fin 2) ≫ eFE = SSet.const F ∧
      stdSimplex.δ (0 : Fin 2) ≫ eFE = SSet.const E ∧
      eFE ∈ stronglySaturatedClosure.{u + 1, u} S₀ ∧
      LocalEquivalences.IsLocal S₀ E ∧
      (∀ d : D₀ _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialRightConeDiagram.app D₀ ≫ q).app (op ⦋0⦌) d) ∧
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialRightConeFunctor.map (SSet.const d) ≫ q ∈
            stronglySaturatedClosure.{u + 1, u} S₀) := by
  let S := stronglySaturatedClosure.{u + 1, u} S₀
  have hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S :=
    (isLeast_stronglySaturatedClosure.{u + 1, u} S₀).1.1
  have hSClass : StronglySaturatedClasses.IsStronglySaturatedClass.{u + 1, u} S :=
    (StronglySaturatedClasses.isStronglySaturatedClass_iff_localEquivalences S).2 hS
  have hPCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P := hPPres.2
  have hPτ : HasSmallKappaFilteredColimits.{u + 1, u, u} P τ :=
    ⟨inferInstance, hτ, fun _ d ↦ hPCol d⟩
  let pF : (Δ[0] : SSet.{u + 1}) ⟶ P := SSet.const F
  let U := simplicialUndercategory pF
  let π : U ⟶ P := simplicialUndercategoryProjection pF
  let : U.Quasicategory := quasicategory_simplicialUndercategory pF
  have hUPres : IsPresentableQuasicategory.{u, u + 1} U := hPPres.simplicialUndercategory pF
  have hUCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} U := hUPres.2
  have hUμ : HasSmallKappaFilteredColimits.{u + 1, u, u} U μ :=
    ⟨inferInstance, hμ, fun _ d ↦ hUCol d⟩
  -- Define the full subcategory `𝒟 ⊆ U` on arrows `F ⟶ F̃` in `S` that are `μ`-compact in `U`
  -- with `F̃` `τ`-compact in `P`.
  let Q : ObjectProperty U.HomotopyCategory := fun x ↦
    let v := HomotopyCategory.objEquiv x
    undercategoryEdge v ∈ S ∧
      IsKappaCompactObject.{u + 1, u, u} μ v ∧
      IsKappaCompactObject.{u + 1, u, u} τ (π.app (op ⦋0⦌) v)
  let 𝒟 := fullSubcategory U Q
  let : 𝒟.toSSet.Quasicategory := fullSubcategory_quasicategory Q
  have hMemD (v : U _⦋0⦌) :
      v ∈ 𝒟.obj (op ⦋0⦌) ↔
        undercategoryEdge v ∈ S ∧
          IsKappaCompactObject.{u + 1, u, u} μ v ∧
          IsKappaCompactObject.{u + 1, u, u} τ (π.app (op ⦋0⦌) v) := by
    rw [mem_fullSubcategory_obj_zero]
    rfl
  -- 1. `𝒟` is essentially `u`-small (a full subcategory of `U^μ`).
  have hD_essSmall : IsEssentiallySmallQuasicategory.{u} 𝒟.toSSet := by
    have hUCompSmall : IsEssentiallySmallQuasicategory.{u}
        (kappaCompactObjects.{u + 1, u, u} U μ).toSSet :=
      hUPres.1.isEssentiallySmallQuasicategory_kappaCompactObjects μ
    refine IsEssentiallySmallQuasicategory.fullSubcategory_mono ?_ hUCompSmall
    intro x hx
    exact hx.2.1
  -- 2. `𝒟` is closed under `μ`-small colimits in `U`, hence `μ`-filtered.
  have hInitP : HasInitialObject P := hasInitialObject_of_admitsSmallColimits hPCol
  have hD_filt : IsKappaFiltered 𝒟.toSSet μ := by
    refine ⟨inferInstance, hμ, fun K hK f ↦ ?_⟩
    let : FunctorToTypes.Small.{u} K := small_of_hasCardinalLT_nondegenerate hK
    obtain ⟨qU, hqUBase, hqUCol⟩ := hUCol (f ≫ 𝒟.ι)
    have hRangeBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ qU) ≤ 𝒟 := by
      rw [hqUBase]
      rintro d _ ⟨x, rfl⟩
      exact (f.app d x).property
    have hVertS (k : K _⦋0⦌) :
        undercategoryEdge ((simplicialRightConeDiagram.app K ≫ qU).app (op ⦋0⦌) k) ∈ S :=
      ((hMemD _).1 (hRangeBase _ ⟨k, rfl⟩)).1
    have hVertμ (k : K _⦋0⦌) :
        IsKappaCompactObject.{u + 1, u, u} μ
          ((simplicialRightConeDiagram.app K ≫ qU).app (op ⦋0⦌) k) :=
      ((hMemD _).1 (hRangeBase _ ⟨k, rfl⟩)).2.1
    have hVertτ (k : K _⦋0⦌) :
        IsKappaCompactObject.{u + 1, u, u} τ
          (π.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ qU).app (op ⦋0⦌) k)) :=
      ((hMemD _).1 (hRangeBase _ ⟨k, rfl⟩)).2.2
    let vApex : U _⦋0⦌ := colimitConeApex qU
    have hvApex_S : undercategoryEdge vApex ∈ S :=
      hS.undercategory_colimit hInitP inferInstance qU hqUCol hVertS
    have hvApex_μ : IsKappaCompactObject.{u + 1, u, u} μ vApex :=
      IsKappaCompactObject.of_isColimitDiagram_smallCardinal hUμ hK qU hqUCol hVertμ
    have hvApex_τ : IsKappaCompactObject.{u + 1, u, u} τ (π.app (op ⦋0⦌) vApex) :=
      isKappaCompactObject_undercategory_colimit_proj hPτ (hK.of_le hμτ) F hF qU hqUCol hVertτ
    have hRangeQ : Subcomplex.range qU ≤ 𝒟 := by
      refine simplicialJoin_range_le_fullSubcategory _ _ hRangeBase ?_
      apply range_le_fullSubcategory_of_vertices
      intro z
      have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      rw [hz]
      have hv : (simplicialRightConePoint.app K ≫ qU).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) = vApex := by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp]; rfl
      change Q (HomotopyCategory.mk ((simplicialRightConePoint.app K ≫ qU).app (op ⦋0⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))))
      rw [hv]
      exact (mem_fullSubcategory_obj_zero Q vApex).1 ((hMemD vApex).2 ⟨hvApex_S, hvApex_μ, hvApex_τ⟩)
    let g : simplicialRightCone K ⟶ 𝒟.toSSet := Subcomplex.lift qU hRangeQ
    refine ⟨g, ?_⟩
    apply (cancel_mono 𝒟.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hqUBase]
  -- 3. Take a `u`-small model `eD : D₀ ⟶ 𝒟` and form the colimit cone `qU : D₀▷ ⟶ U`.
  obtain ⟨D₀, hD₀Small, hD₀Q, eD, heD⟩ := hD_essSmall
  have hD₀_filt : IsKappaFiltered D₀ μ :=
    (isKappaFiltered_iff_of_categoricalEquivalence heD).2 hD_filt
  obtain ⟨qU, hqUBase, hqUCol⟩ := hUCol (eD ≫ 𝒟.ι)
  let vInf : U _⦋0⦌ := colimitConeApex qU
  let qP : simplicialRightCone D₀ ⟶ P := qU ≫ π
  let E : P _⦋0⦌ := π.app (op ⦋0⦌) vInf
  have hqPCol : IsColimitDiagram qP :=
    (isColimitDiagram_iff_comp_of_isLeftFibration π
      (isLeftFibration_simplicialUndercategoryProjection pF)
      hD₀_filt.isWeaklyContractible qU).1 hqUCol
  have hqPApex : simplicialRightConePoint.app D₀ ≫ qP = SSet.const E := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    dsimp only [qP, E, vInf, colimitConeApex]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
  have hvInf_S : undercategoryEdge vInf ∈ S := by
    refine hS.undercategory_colimit hInitP hD₀Small qU hqUCol fun d ↦ ?_
    rw [hqUBase]
    exact ((hMemD _).1 ((eD.app (op ⦋0⦌) d).property)).1
  have hBaseMem (d : D₀ _⦋0⦌) :
      undercategoryEdge ((simplicialRightConeDiagram.app D₀ ≫ qU).app (op ⦋0⦌) d) ∈ S ∧
      IsKappaCompactObject.{u + 1, u, u} μ
        ((simplicialRightConeDiagram.app D₀ ≫ qU).app (op ⦋0⦌) d) ∧
      IsKappaCompactObject.{u + 1, u, u} τ
        (π.app (op ⦋0⦌) ((simplicialRightConeDiagram.app D₀ ≫ qU).app (op ⦋0⦌) d)) := by
    rw [hqUBase]
    exact (hMemD _).1 (eD.app (op ⦋0⦌) d).property
  -- 4. Prove that `E` is `S₀`-local using codiagonals + Lemma 1.2 + essential surjectivity of `eD`.
  have hE_local : LocalEquivalences.IsLocal S₀ E := by
    rw [LocalEquivalences.isLocal_iff_nativePrecomposition]
    intro f hf
    obtain ⟨a, b, t, htS, haμ, hbμ, hCrit⟩ := hCod f hf
    apply hCrit
    intro n uHom
    obtain ⟨uEdge, huEdge⟩ := exists_edge_of_homotopyCategory_hom uHom
    -- Factor `uEdge : a n ⟶ E` through a cone leg at some `d : D₀ _⦋0⦌`.
    obtain ⟨d, T, hTd0, hTd1⟩ := (haμ n).exists_triangle_along_filteredConeLeg
      hD₀_filt qP hqPCol hqPApex uEdge
    let v_d : U _⦋0⦌ := (simplicialRightConeDiagram.app D₀ ≫ qU).app (op ⦋0⦌) d
    have hvd_mem := hBaseMem d
    let legP : (Δ[1] : SSet.{u + 1}) ⟶ P :=
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const d) ≫ qP
    let legU : (Δ[1] : SSet.{u + 1}) ⟶ U :=
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const d) ≫ qU
    have hlegP_eq : legP = legU ≫ π := by dsimp only [legP, legU, qP]; simp [Category.assoc]
    have hlegP_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ legP) = π.app (op ⦋0⦌) v_d := by
      dsimp only [legP, qP, v_d]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialRightConeDiagram.app Δ[0] := by
        apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
      rw [h1, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
      change SSet.yonedaEquiv (SSet.const d ≫ simplicialRightConeDiagram.app D₀ ≫ qU ≫ π) = _
      rw [← Category.assoc (simplicialRightConeDiagram.app D₀), SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    have hlegP_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ legP) = E := by
      dsimp only [legP]
      rw [← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialRightConePoint.app Δ[0] := by
        apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
      rw [h0, ← Category.assoc, simplicialRightConePoint_comp_map, hqPApex, SSet.yonedaEquiv_const]
    let legPEdge : Edge (π.app (op ⦋0⦌) v_d) E := Edge.mk (SSet.yonedaEquiv legP)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hlegP_src])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hlegP_tgt])
    let u0Edge : Edge (a n) (π.app (op ⦋0⦌) v_d) :=
      Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h12 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
              stdSimplex.δ (2 : Fin 3) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
          rw [h12, Category.assoc, hTd1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
            uEdge.src_eq]; rfl)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h02 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
              stdSimplex.δ (2 : Fin 3) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
          rw [h02, Category.assoc, hTd0, hlegP_src])
    have huFactor : uHom = HomotopyCategory.homMk u0Edge ≫ HomotopyCategory.homMk legPEdge := by
      rw [← huEdge]
      symm
      exact HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.mk (SSet.yonedaEquiv T)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hTd0]; rfl)
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hTd1, Equiv.apply_symm_apply]))
    -- Apply Lemma 1.2 to extend `u0Edge` along `t n` in `𝒟`.
    obtain ⟨v', eVV', wEdge, hv'S, hv'μ, hv'τ, hExt⟩ :=
      exists_pushout_in_undercategory_of_compact hPCol hS hμ hτ hμτ hF (t n) (htS n)
        (haμ n) (hbμ n) v_d hvd_mem.1 hvd_mem.2.1 hvd_mem.2.2 u0Edge
    -- Lift `eVV' : v_d ⟶ v'` to `D₀` via the equivalence `eD : D₀ ≃ 𝒟`.
    have heDEq : (mapHomotopyCategory eD).IsEquivalence :=
      SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eD heD)
    let : (mapHomotopyCategory eD).EssSurj := heDEq.essSurj
    let : (mapHomotopyCategory eD).Full := heDEq.full
    let v'D : 𝒟.toSSet _⦋0⦌ := ⟨v', (hMemD v').2 ⟨hv'S, hv'μ, hv'τ⟩⟩
    let d' := (mapHomotopyCategory eD).objPreimage (HomotopyCategory.mk v'D)
    let jD : (mapHomotopyCategory eD).obj d' ≅ HomotopyCategory.mk v'D :=
      (mapHomotopyCategory eD).objObjPreimageIso (HomotopyCategory.mk v'D)
    obtain ⟨d'_v, hd'_v⟩ := HomotopyCategory.objEquiv.symm.surjective d'
    have jD' : (mapHomotopyCategory eD).obj (HomotopyCategory.mk d'_v) ≅ HomotopyCategory.mk v'D :=
      eqToIso (congrArg (mapHomotopyCategory eD).obj hd'_v) ≪≫ jD
    have hvd_eq : v_d = (eD.app (op ⦋0⦌) d).val := by
      dsimp only [v_d]; rw [hqUBase]; rfl
    let eVV'_D : HomotopyCategory.mk (eD.app (op ⦋0⦌) d) ⟶ HomotopyCategory.mk v'D :=
      (isFullyFaithful_fullSubcategory_ι Q).ordinary.some.preimage
        (eqToHom (congrArg HomotopyCategory.mk hvd_eq.symm) ≫ HomotopyCategory.homMk eVV')
    let kHom : HomotopyCategory.mk d ⟶ HomotopyCategory.mk d'_v :=
      (mapHomotopyCategory eD).preimage (eVV'_D ≫ jD'.inv)
    obtain ⟨kEdge, hkEdge⟩ := exists_edge_of_homotopyCategory_hom kHom
    -- Restrict `qU` to `kEdge : d ⟶ d'_v` via `coneLeg_comp_homMk`.
    have hConeComm := coneLeg_comp_homMk qU kEdge
    let legUd' : Edge ((simplicialRightConeDiagram.app D₀ ≫ qU).app (op ⦋0⦌) d'_v) vInf :=
      Edge.mk (SSet.yonedaEquiv
        ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const d'_v) ≫ qU))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
              simplicialRightConeDiagram.app Δ[0] := by
            apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
          rw [h1, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
          change SSet.yonedaEquiv (SSet.const d'_v ≫ simplicialRightConeDiagram.app D₀ ≫ qU) = _
          rw [SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
              simplicialRightConePoint.app Δ[0] := by
            apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
          rw [h0, ← Category.assoc, simplicialRightConePoint_comp_map]; rfl)
    let legUd : Edge v_d vInf := Edge.mk (SSet.yonedaEquiv legU)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
            simplicialRightConeDiagram.app Δ[0] := by
          apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
        rw [h1, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
        change SSet.yonedaEquiv (SSet.const d ≫ simplicialRightConeDiagram.app D₀ ≫ qU) = _
        rw [SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
            simplicialRightConePoint.app Δ[0] := by
          apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
        rw [h0, ← Category.assoc, simplicialRightConePoint_comp_map]; rfl)
    have hvd'_eq : (simplicialRightConeDiagram.app D₀ ≫ qU).app (op ⦋0⦌) d'_v =
        (eD.app (op ⦋0⦌) d'_v).val := by rw [hqUBase]; rfl
    let jU : HomotopyCategory.mk ((simplicialRightConeDiagram.app D₀ ≫ qU).app (op ⦋0⦌) d'_v) ≅
        HomotopyCategory.mk v' :=
      eqToIso (congrArg HomotopyCategory.mk hvd'_eq) ≪≫ (mapHomotopyCategory 𝒟.ι).mapIso jD'
    have hBaseMap : HomotopyCategory.homMk (kEdge.map (simplicialRightConeDiagram.app D₀ ≫ qU)) =
        HomotopyCategory.homMk eVV' ≫ jU.inv := by
      have h1 : HomotopyCategory.homMk (kEdge.map (simplicialRightConeDiagram.app D₀ ≫ qU)) =
          eqToHom (congrArg HomotopyCategory.mk hvd_eq) ≫
            (mapHomotopyCategory 𝒟.ι).map ((mapHomotopyCategory eD).map (HomotopyCategory.homMk kEdge)) ≫
            eqToHom (congrArg HomotopyCategory.mk hvd'_eq.symm) :=
        (homMk_map_of_eq hqUBase kEdge).trans (by congr 1)
      rw [h1, hkEdge, (mapHomotopyCategory eD).map_preimage, Functor.map_comp,
        (isFullyFaithful_fullSubcategory_ι Q).ordinary.some.map_preimage]
      simp [jU, Category.assoc]
    have hUComm : HomotopyCategory.homMk eVV' ≫ (jU.inv ≫ HomotopyCategory.homMk legUd') =
        HomotopyCategory.homMk legUd := by
      dsimp only at hConeComm
      rw [hBaseMap, Category.assoc] at hConeComm
      exact hConeComm
    have hPComm := congrArg (mapHomotopyCategory π).map hUComm
    rw [Functor.map_comp] at hPComm
    have hLegPEq : (mapHomotopyCategory π).map (HomotopyCategory.homMk legUd) =
        HomotopyCategory.homMk legPEdge := by
      change HomotopyCategory.homMk (legUd.map π) = HomotopyCategory.homMk legPEdge
      congr 1
    rw [hLegPEq] at hPComm
    refine ⟨HomotopyCategory.homMk wEdge ≫
        (mapHomotopyCategory π).map (jU.inv ≫ HomotopyCategory.homMk legUd'), ?_⟩
    rw [← Category.assoc, hExt, Category.assoc,
      show HomotopyCategory.homMk (eVV'.map π) =
        (mapHomotopyCategory π).map (HomotopyCategory.homMk eVV') from rfl,
      hPComm, huFactor]
  -- 5. Package the conclusion!
  refine ⟨D₀, hD₀Small, hD₀Q, qP, E, undercategoryEdge vInf, hD₀_filt, hqPCol, hqPApex,
    LocalEquivalences.undercategoryEdge_source vInf, ?_, hvInf_S, hE_local, fun d ↦ ⟨?_, ?_⟩⟩
  · apply SSet.yonedaEquiv.injective
    rw [undercategoryEdge_tgt_eq_proj F vInf, SSet.yonedaEquiv_const]
  · exact (hBaseMem d).2.2
  · let legU : (Δ[1] : SSet.{u + 1}) ⟶ U :=
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const d) ≫ qU
    obtain ⟨hd2, hd0, hd1⟩ := triangle_of_undercategoryEdge F legU
    have hSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ legU) =
        (simplicialRightConeDiagram.app D₀ ≫ qU).app (op ⦋0⦌) d := by
      dsimp only [legU]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialRightConeDiagram.app Δ[0] := by
        apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
      rw [h1, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
      change SSet.yonedaEquiv (SSet.const d ≫ simplicialRightConeDiagram.app D₀ ≫ qU) = _
      rw [SSet.const_comp, SSet.yonedaEquiv_const]; rfl
    have hTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ legU) = vInf := by
      dsimp only [legU, vInf, colimitConeApex]
      rw [← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialRightConePoint.app Δ[0] := by
        apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
      rw [h0, ← Category.assoc, simplicialRightConePoint_comp_map]; rfl
    rw [hSrc] at hd2
    rw [hTgt] at hd1
    have hEq : (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const d) ≫ qP = legU ≫ π := by
      dsimp only [legU, qP]; simp [Category.assoc]
    rw [hEq, ← hd0]
    exact (hSClass.twoOfThree _).2.1 (hd2.symm ▸ (hBaseMem d).1) (hd1.symm ▸ hvInf_S)

/-! ### Section 3: Pullback closure of `(printedPresheaves C)^τ` at every uncountable regular `τ` -/

private theorem hasSharpCardinalBound_aleph0 {τ : Cardinal.{u}} (hτ : τ.IsRegular) :
    HasSharpCardinalBound Cardinal.aleph0.{u} τ := by
  intro a ha b hb
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hb
  induction n with
  | zero =>
    rw [Nat.cast_zero, Cardinal.power_zero]
    exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans_le hτ.aleph0_le
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, Cardinal.power_add, Cardinal.power_one]
    exact Cardinal.mul_lt_of_lt hτ.aleph0_le (ih Cardinal.natCast_lt_aleph0) ha

/-- In `printedPresheaves C`, there is a cardinal threshold `κ_P` above which `P^τ` is closed under
pullbacks for **every** regular cardinal `τ ≥ κ_P` (no sharpness hypothesis needed). -/
private theorem exists_pullbackClosedCompactObjects_printedPresheaves (C : SSet.{u}) :
    ∃ κ_P : Cardinal.{u}, ∀ {τ : Cardinal.{u}}, τ.IsRegular → κ_P ≤ τ →
      ∀ sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ printedPresheaves C,
        IsPullbackSquare sq →
        IsKappaCompactObject.{u + 1, u, u} τ (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) →
        IsKappaCompactObject.{u + 1, u, u} τ (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) →
        IsKappaCompactObject.{u + 1, u, u} τ (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) →
        IsKappaCompactObject.{u + 1, u, u} τ (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
  let P := printedPresheaves C
  have hAcc := PresheafPresentabilityUniversal.isKappaAccessibleQuasicategory_printedPresheaves C
    Cardinal.isRegular_aleph0
  obtain ⟨hCol, B, hBQ, hBSmall, f, hf, hComp, hGen⟩ := hAcc
  have hBN : Small.{u} B.N := by
    let _ : ∀ n : ℕ, Small.{u} (B _⦋n⦌) := fun n ↦ hBSmall (op ⦋n⦌)
    let _ : Small.{u} (Σ n : ℕ, B _⦋n⦌) := inferInstance
    exact small_of_injective (f := fun s : B.N ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ, B _⦋n⦌))
      fun s₁ s₂ h ↦ by
        cases s₁ with | mk d₁ x₁ => cases s₂ with | mk d₂ x₂ =>
          dsimp only at h
          have hd : d₁ = d₂ := congrArg Sigma.fst h
          subst hd
          congr 1
          exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  let κ_B : Cardinal.{u} := Order.succ (Cardinal.mk (Shrink.{u} B.N))
  refine ⟨max (Order.succ Cardinal.aleph0.{u}) κ_B, fun {τ} hτ hκτ sq hsq h10 h01 h11 ↦ ?_⟩
  have hτ₀ : Cardinal.aleph0.{u} < τ :=
    (Order.lt_succ _).trans_le ((le_max_left _ _).trans hκτ)
  have hBsmall : IsKappaSmall B τ := by
    have h1 : HasCardinalLT B.N κ_B := by
      rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} B.N) κ_B, hasCardinalLT_iff_cardinal_mk_lt]
      exact Order.lt_succ _
    exact h1.of_le ((le_max_right _ _).trans hκτ)
  let c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ P := horn22LeftConeIsoSquare.hom ≫ sq
  have hHorn22Inr :
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom ≫
        squareIsoNerve.hom =
      horn22IsoNerveCospan.hom ≫
        nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
        joinCospanNerveIsoSquare.hom := by
    change simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom = _
    dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
      Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']
  have hHorn22Inl :
      simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom ≫
        squareIsoNerve.hom =
      SSet.const ((Functor.const _).obj (⟨(0, 0)⟩ : SquarePoset.{u + 1})) := by
    change simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom = _
    apply nerve_poset_hom_ext
    intro y
    dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    rfl
  have hBase (v : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ c).app (op ⦋0⦌) v) := by
    have hSub : v.val = stdSimplex.obj₀Equiv.symm 0 ∨
        v.val = stdSimplex.obj₀Equiv.symm 1 ∨ v.val = stdSimplex.obj₀Equiv.symm 2 := by
      obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective v.val
      fin_cases k
      · left; exact hk.symm
      · right; left; exact hk.symm
      · right; right; exact hk.symm
    have hN (y : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) :=
      congrArg (fun m ↦ m.app (op ⦋0⦌) y) hHorn22Inr
    have hInj : Function.Injective (squareIsoNerve.{u + 1}.hom.app (op ⦋0⦌)) :=
      (CategoryTheory.mono_iff_injective _).1 inferInstance
    have hApp : (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ c).app (op ⦋0⦌) v =
        sq.app (op ⦋0⦌) ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
          horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v) := by
      dsimp only [c]; rw [← Category.assoc]; rfl
    rw [hApp]
    rcases hSub with h0 | h1 | h2
    · have hv : (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
          horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v =
          (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
        apply hInj
        have hEq : v = ⟨stdSimplex.obj₀Equiv.symm 0, h0 ▸ v.property⟩ := Subtype.ext h0
        rw [hEq]
        exact (hN ⟨stdSimplex.obj₀Equiv.symm 0, h0 ▸ v.property⟩).trans
          (by apply ComposableArrows.ext₀; rfl)
      rw [hv]; exact h10
    · have hv : (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
          horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v =
          (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
        apply hInj
        have hEq : v = ⟨stdSimplex.obj₀Equiv.symm 1, h1 ▸ v.property⟩ := Subtype.ext h1
        rw [hEq]
        exact (hN ⟨stdSimplex.obj₀Equiv.symm 1, h1 ▸ v.property⟩).trans
          (by apply ComposableArrows.ext₀; rfl)
      rw [hv]; exact h01
    · have hv : (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
          horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) v =
          (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
        apply hInj
        have hEq : v = ⟨stdSimplex.obj₀Equiv.symm 2, h2 ▸ v.property⟩ := Subtype.ext h2
        rw [hEq]
        exact (hN ⟨stdSimplex.obj₀Equiv.symm 2, h2 ▸ v.property⟩).trans
          (by apply ComposableArrows.ext₀; rfl)
      rw [hv]; exact h11
  have hApex : c.app (op ⦋0⦌) (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u + 1})) =
      sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    have hInl : simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom =
        SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      apply (cancel_mono squareIsoNerve.{u + 1}.hom).1
      rw [Category.assoc, hHorn22Inl, SSet.const_comp]
      apply congrArg SSet.const
      apply ComposableArrows.ext₀; rfl
    dsimp only [c, simplicialLeftConeVertex]
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv
      ((simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom) ≫ sq) = _
    rw [hInl, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← hApex]
  exact IsKappaCompactObject.of_isLimitDiagram_finite hCol hτ hτ₀
    (hasSharpCardinalBound_aleph0 hτ) hBsmall f hf hComp hGen c hsq hBase

/-! ### Section 4: Cospan gluing, pullback comparison, and representable pullback compactness -/

/-- `Λ[2, 2]` vertex `0` maps to `(1, 0)`, `1` to `(0, 1)`, `2` to `(1, 1)`, and the cone point
to `(0, 0)` under `horn22LeftConeIsoSquare.hom`. -/
private theorem horn22LeftConeIsoSquare_hom_inr_nerve :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ≫
      horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
    horn22IsoNerveCospan.hom ≫
      nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
      joinCospanNerveIsoSquare.hom := by
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']

private theorem horn22LeftConeIsoSquare_hom_inl_const :
    simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom =
      SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
  apply (cancel_mono squareIsoNerve.{u + 1}.hom).1
  rw [Category.assoc, SSet.const_comp]
  change simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Λ[2, 2] : SSet.{u + 1}) ≫
      horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom = _
  apply nerve_poset_hom_ext
  intro y
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rfl

private theorem mem_horn22_vertex (k : Fin 3) :
    (stdSimplex.obj₀Equiv.symm k : (Δ[2] : SSet.{u + 1}) _⦋0⦌) ∈
      (horn 2 (2 : Fin 3) : (Δ[2] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := by
  rw [SSet.horn_obj_zero]; trivial

private theorem horn22LeftConeIsoSquare_hom_vertex (k : Fin 3) :
    (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom).app
        (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, mem_horn22_vertex k⟩ =
      match k with
      | 0 => (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
      | 1 => (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)
      | 2 => (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
  have hInj : Function.Injective (squareIsoNerve.{u + 1}.hom.app (op ⦋0⦌)) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  apply hInj
  have hN := congrArg (fun m ↦ m.app (op ⦋0⦌)
    ⟨stdSimplex.obj₀Equiv.symm k, mem_horn22_vertex k⟩)
    horn22LeftConeIsoSquare_hom_inr_nerve.{u}
  fin_cases k <;> exact hN.trans (by apply ComposableArrows.ext₀; rfl)

private theorem horn22LeftConeIsoSquare_hom_vertex0 :
    (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom).app
        (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, mem_horn22_vertex 0⟩ =
      (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) :=
  horn22LeftConeIsoSquare_hom_vertex 0

private theorem horn22LeftConeIsoSquare_hom_vertex1 :
    (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom).app
        (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 1, mem_horn22_vertex 1⟩ =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) :=
  horn22LeftConeIsoSquare_hom_vertex 1

private theorem horn22LeftConeIsoSquare_hom_vertex2 :
    (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom).app
        (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ =
      (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) :=
  horn22LeftConeIsoSquare_hom_vertex 2

private theorem uncurry_const_functionSpaceVertex {K X : SSet.{u + 1}} (g : K ⟶ X) :
    uncurry (SSet.const (X := (Δ[0] : SSet.{u + 1})) (functionSpaceVertexEquiv K X g)) =
      fst K Δ[0] ≫ g := by
  have h := uncurry_functionSpaceDiagramPoint g (Δ[0] : SSet.{u + 1})
  have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h0, Category.id_comp] at h
  exact h

/-- The cospan `Λ[2, 2] ⟶ X` underlying a square `sq : Δ[1] ⊗ Δ[1] ⟶ X`. -/
private abbrev cospanOfSquare {X : SSet.{u + 1}} (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) :
    (Λ[2, 2] : SSet.{u + 1}) ⟶ X :=
  simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ horn22LeftConeIsoSquare.hom ≫ sq

/-- A simplex of `Λ[2, 2]` avoids either `1` or `0` in `Fin 3`. -/
private theorem horn22_simplex_avoids {n : ℕ}
    (u : (Λ[2, 2] : SSet.{u + 1}) _⦋n⦌) :
    (∀ i : Fin (n + 1), stdSimplex.asOrderHom u.val i ≠ 1) ∨
      (∀ i : Fin (n + 1), stdSimplex.asOrderHom u.val i ≠ 0) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨i₁, hi₁⟩, ⟨i₀, hi₀⟩⟩
  have hmem := u.property
  rw [SSet.mem_horn_iff_notMem_range] at hmem
  rcases hmem with ⟨j, hjne, hjnot⟩
  fin_cases j
  · exact hjnot ⟨i₀, hi₀⟩
  · exact hjnot ⟨i₁, hi₁⟩
  · exact hjne rfl

private theorem fin3_to_fin2_0_mono {a b : Fin 3} (h : a ≤ b) :
    (if a = 0 then (0 : Fin 2) else 1) ≤ (if b = 0 then 0 else 1) := by
  decide +revert

private theorem fin3_to_fin2_1_mono {a b : Fin 3} (h : a ≤ b) :
    (if a = 2 then (1 : Fin 2) else 0) ≤ (if b = 2 then 1 else 0) := by
  decide +revert

private theorem fin22_to_fin3_iso_mono {a₁ a₂ b₁ b₂ : Fin 2} (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂) :
    (if a₁ = 0 then (0 : Fin 3) else if b₁ = 0 then 1 else 2) ≤
      (if a₂ = 0 then 0 else if b₂ = 0 then 1 else 2) := by
  decide +revert

private theorem fin23_to_fin4_retZ_mono {a₁ a₂ : Fin 2} {b₁ b₂ : Fin 3} (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂) :
    (if a₁ = 0 then (0 : Fin 4) else b₁.succ) ≤ (if a₂ = 0 then 0 else b₂.succ) := by
  decide +revert

private theorem fin23_to_fin4_retA_mono {a₁ a₂ : Fin 2} {b₁ b₂ : Fin 3} (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂) :
    (if a₁ = 0 then b₁.castSucc else (3 : Fin 4)) ≤ (if a₂ = 0 then b₂.castSucc else 3) := by
  decide +revert

private theorem fin22_to_fin3_retA1_mono {a₁ a₂ b₁ b₂ : Fin 2} (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂) :
    (if a₁ = 0 then (if b₁ = 0 then (0 : Fin 3) else 1) else 2) ≤
      (if a₂ = 0 then (if b₂ = 0 then 0 else 1) else 2) := by
  decide +revert

private def horn22ToEdge0 {n : ℕ} (u : (Λ[2, 2] : SSet.{u + 1}) _⦋n⦌) : (Δ[1] : SSet.{u + 1}) _⦋n⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if stdSimplex.asOrderHom u.val i = 0 then 0 else 1, fun _ _ hij ↦
      fin3_to_fin2_0_mono ((stdSimplex.asOrderHom u.val).monotone hij)⟩)

private def horn22ToEdge1 {n : ℕ} (u : (Λ[2, 2] : SSet.{u + 1}) _⦋n⦌) : (Δ[1] : SSet.{u + 1}) _⦋n⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if stdSimplex.asOrderHom u.val i = 2 then 1 else 0, fun _ _ hij ↦
      fin3_to_fin2_1_mono ((stdSimplex.asOrderHom u.val).monotone hij)⟩)

/-- Glue two morphisms `H₀, H₁ : Δ[1] ⊗ A ⟶ X` agreeing on `{1} ⊗ A` into a morphism
`Λ[2, 2] ⊗ A ⟶ X`, where `H₀` is placed on the face `0 → 2` (`horn.ι 2 1`) and `H₁` on the face
`1 → 2` (`horn.ι 2 0`). -/
private noncomputable def horn22ProdGlue {A X : SSet.{u + 1}}
    (H₀ H₁ : (Δ[1] : SSet.{u + 1}) ⊗ A ⟶ X)
    (hAgree : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 A) ≫ H₀ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 A) ≫ H₁) :
    (Λ[2, 2] : SSet.{u + 1}) ⊗ A ⟶ X := by
  have hOverlap {n : ℕ} (u : (Λ[2, 2] : SSet.{u + 1}) _⦋n⦌) (a : A _⦋n⦌)
      (h0 : ∀ i, stdSimplex.asOrderHom u.val i ≠ 0)
      (h1 : ∀ i, stdSimplex.asOrderHom u.val i ≠ 1) :
      H₀.app (op ⦋n⦌) (horn22ToEdge0 u, a) = H₁.app (op ⦋n⦌) (horn22ToEdge1 u, a) := by
    have he0 : horn22ToEdge0 u =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : A ⟶ Δ[1]).app (op ⦋n⦌) a := by
      apply stdSimplex.ext; intro i
      show (if stdSimplex.asOrderHom u.val i = 0 then (0 : Fin 2) else 1) = 1
      simp only [h0 i, ↓reduceIte]
    have he1 : horn22ToEdge1 u =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : A ⟶ Δ[1]).app (op ⦋n⦌) a := by
      apply stdSimplex.ext; intro i
      show (if stdSimplex.asOrderHom u.val i = 2 then (1 : Fin 2) else 0) = 1
      have h2 : stdSimplex.asOrderHom u.val i = 2 := by
        have h0' := h0 i; have h1' := h1 i
        generalize hv : stdSimplex.asOrderHom u.val i = v at h0' h1' ⊢
        fin_cases v
        · exact absurd rfl h0'
        · exact absurd rfl h1'
        · rfl
      simp only [h2, ↓reduceIte]
    rw [he0, he1]
    exact congrArg (fun m : A ⟶ X ↦ m.app (op ⦋n⦌) a) hAgree
  refine
    { app := fun ⟨n⟩ ↦ TypeCat.ofHom fun p ↦
        if ∀ i : Fin (n.len + 1), stdSimplex.asOrderHom p.1.val i ≠ 1 then
          H₀.app (op n) (horn22ToEdge0 p.1, p.2)
        else
          H₁.app (op n) (horn22ToEdge1 p.1, p.2)
      naturality := fun ⟨m⟩ ⟨n⟩ f ↦ by
        ext ⟨u, a⟩
        change (if ∀ i : Fin (n.len + 1), stdSimplex.asOrderHom (((Λ[2, 2] : SSet.{u + 1}).map f u).val) i ≠ 1 then
            H₀.app (op n) (horn22ToEdge0 ((Λ[2, 2] : SSet.{u + 1}).map f u), A.map f a)
          else
            H₁.app (op n) (horn22ToEdge1 ((Λ[2, 2] : SSet.{u + 1}).map f u), A.map f a)) =
          X.map f (if ∀ i : Fin (m.len + 1), stdSimplex.asOrderHom u.val i ≠ 1 then
            H₀.app (op m) (horn22ToEdge0 u, a)
          else
            H₁.app (op m) (horn22ToEdge1 u, a))
        have hMap0 : (Δ[1] : SSet.{u + 1}).map f (horn22ToEdge0 u) = horn22ToEdge0 ((Λ[2, 2] : SSet.{u + 1}).map f u) := by
          apply stdSimplex.ext; intro i; rfl
        have hMap1 : (Δ[1] : SSet.{u + 1}).map f (horn22ToEdge1 u) = horn22ToEdge1 ((Λ[2, 2] : SSet.{u + 1}).map f u) := by
          apply stdSimplex.ext; intro i; rfl
        split_ifs with h₁ h₂ h₃
        · have hn := congrArg (fun g ↦ g (horn22ToEdge0 u, a)) (H₀.naturality f)
          dsimp only [types_comp_apply] at hn
          rw [← hn]
          exact congrArg (H₀.app (op n)) (Prod.ext hMap0.symm rfl)
        · have h0u : ∀ i, stdSimplex.asOrderHom u.val i ≠ 0 :=
            (horn22_simplex_avoids u).resolve_left h₂
          have h0fu : ∀ i, stdSimplex.asOrderHom (((Λ[2, 2] : SSet.{u + 1}).map f u).val) i ≠ 0 :=
            fun i ↦ h0u (f.unop.toOrderHom i)
          have hn := congrArg (fun g ↦ g (horn22ToEdge1 u, a)) (H₁.naturality f)
          dsimp only [types_comp_apply] at hn
          rw [← hn]
          have hStep : ((Δ[1] ⊗ A).map f) (horn22ToEdge1 u, a) =
              (horn22ToEdge1 ((Λ[2, 2] : SSet.{u + 1}).map f u), A.map f a) :=
            Prod.ext hMap1 rfl
          rw [hStep]
          exact hOverlap _ _ h0fu h₁
        · exfalso; apply h₁; intro i; exact h₃ (f.unop.toOrderHom i)
        · have hn := congrArg (fun g ↦ g (horn22ToEdge1 u, a)) (H₁.naturality f)
          dsimp only [types_comp_apply] at hn
          rw [← hn]
          exact congrArg (H₁.app (op n)) (Prod.ext hMap1.symm rfl) }

private theorem horn22ProdGlue_ι₁ {A X : SSet.{u + 1}}
    (H₀ H₁ : (Δ[1] : SSet.{u + 1}) ⊗ A ⟶ X)
    (hAgree : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 A) ≫ H₀ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 A) ≫ H₁) :
    (horn.ι 2 (1 : Fin 3) (by decide) ▷ A) ≫ horn22ProdGlue H₀ H₁ hAgree = H₀ := by
  ext ⟨n⟩ ⟨e, a⟩
  have hAv : ∀ i : Fin (n.len + 1),
      stdSimplex.asOrderHom ((horn.ι 2 (1 : Fin 3) (by decide)).app (op n) e).val i ≠ 1 := by
    intro i
    change Fin.succAbove (1 : Fin 3) (stdSimplex.asOrderHom e i) ≠ 1
    exact Fin.succAbove_ne 1 _
  change (if ∀ i : Fin (n.len + 1),
      stdSimplex.asOrderHom ((horn.ι 2 (1 : Fin 3) (by decide)).app (op n) e).val i ≠ 1 then _ else _) = _
  rw [ite_eq_left_iff.2 fun h ↦ absurd hAv h]
  exact congrArg (H₀.app (op n)) (Prod.ext (by
    apply stdSimplex.ext; intro i
    show (if Fin.succAbove (1 : Fin 3) (stdSimplex.asOrderHom e i) = 0 then (0 : Fin 2) else 1) =
      stdSimplex.asOrderHom e i
    generalize hv : stdSimplex.asOrderHom e i = v; fin_cases v <;> decide) rfl)

private theorem horn22ProdGlue_ι₀ {A X : SSet.{u + 1}}
    (H₀ H₁ : (Δ[1] : SSet.{u + 1}) ⊗ A ⟶ X)
    (hAgree : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 A) ≫ H₀ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 A) ≫ H₁) :
    (horn.ι 2 (0 : Fin 3) (by decide) ▷ A) ≫ horn22ProdGlue H₀ H₁ hAgree = H₁ := by
  ext ⟨n⟩ ⟨e, a⟩
  have hAv0 : ∀ i : Fin (n.len + 1),
      stdSimplex.asOrderHom ((horn.ι 2 (0 : Fin 3) (by decide)).app (op n) e).val i ≠ 0 := by
    intro i
    change Fin.succAbove (0 : Fin 3) (stdSimplex.asOrderHom e i) ≠ 0
    exact Fin.succAbove_ne 0 _
  change (if ∀ i : Fin (n.len + 1),
      stdSimplex.asOrderHom ((horn.ι 2 (0 : Fin 3) (by decide)).app (op n) e).val i ≠ 1 then
      H₀.app (op n) (horn22ToEdge0 ((horn.ι 2 (0 : Fin 3) (by decide)).app (op n) e), a)
    else
      H₁.app (op n) (horn22ToEdge1 ((horn.ι 2 (0 : Fin 3) (by decide)).app (op n) e), a)) = _
  split_ifs with hAv1
  · have hEq0 : horn22ToEdge0 ((horn.ι 2 (0 : Fin 3) (by decide)).app (op n) e) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : A ⟶ Δ[1]).app (op n) a := by
      apply stdSimplex.ext; intro i
      show (if stdSimplex.asOrderHom ((horn.ι 2 (0 : Fin 3) (by decide)).app (op n) e).val i = 0
        then (0 : Fin 2) else 1) = 1
      simp only [hAv0 i, ↓reduceIte]
    have he1 : e =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : A ⟶ Δ[1]).app (op n) a := by
      apply stdSimplex.ext; intro i
      have hne1 := hAv1 i
      change Fin.succAbove (0 : Fin 3) (stdSimplex.asOrderHom e i) ≠ 1 at hne1
      show stdSimplex.asOrderHom e i = 1
      generalize hv : stdSimplex.asOrderHom e i = v at hne1 ⊢
      fin_cases v
      · exact absurd rfl hne1
      · rfl
    rw [hEq0, he1]
    exact congrArg (fun m : A ⟶ X ↦ m.app (op n) a) hAgree
  · exact congrArg (H₁.app (op n)) (Prod.ext (by
      apply stdSimplex.ext; intro i
      show (if Fin.succAbove (0 : Fin 3) (stdSimplex.asOrderHom e i) = 2 then (1 : Fin 2) else 0) =
        stdSimplex.asOrderHom e i
      generalize hv : stdSimplex.asOrderHom e i = v; fin_cases v <;> decide) rfl)

private theorem horn22_hom_ext {X : SSet.{u + 1}} {d₁ d₂ : (Λ[2, 2] : SSet.{u + 1}) ⟶ X}
    (h1 : horn.ι 2 (1 : Fin 3) (by decide) ≫ d₁ = horn.ι 2 (1 : Fin 3) (by decide) ≫ d₂)
    (h0 : horn.ι 2 (0 : Fin 3) (by decide) ≫ d₁ = horn.ι 2 (0 : Fin 3) (by decide) ≫ d₂) :
    d₁ = d₂ := by
  ext ⟨n⟩ u
  rcases horn22_simplex_avoids u with hAv1 | hAv0
  · let e : (Δ[1] : SSet.{u + 1}) _⦋n.len⦌ :=
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦ if stdSimplex.asOrderHom u.val i = 0 then 0 else 1, fun _ _ hij ↦
          fin3_to_fin2_0_mono ((stdSimplex.asOrderHom u.val).monotone hij)⟩)
    have hu : (horn.ι 2 (1 : Fin 3) (by decide)).app (op n) e = u := by
      apply Subtype.ext; apply stdSimplex.ext; intro i
      have hne := hAv1 i
      show Fin.succAbove (1 : Fin 3) (if stdSimplex.asOrderHom u.val i = 0 then 0 else 1) =
        stdSimplex.asOrderHom u.val i
      generalize hv : stdSimplex.asOrderHom u.val i = v at hne ⊢
      fin_cases v
      · rfl
      · exact absurd rfl hne
      · rfl
    rw [← hu]
    exact congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⟶ X ↦ m.app (op n) e) h1
  · let e : (Δ[1] : SSet.{u + 1}) _⦋n.len⦌ :=
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦ if stdSimplex.asOrderHom u.val i = 2 then 1 else 0, fun _ _ hij ↦
          fin3_to_fin2_1_mono ((stdSimplex.asOrderHom u.val).monotone hij)⟩)
    have hu : (horn.ι 2 (0 : Fin 3) (by decide)).app (op n) e = u := by
      apply Subtype.ext; apply stdSimplex.ext; intro i
      have hne := hAv0 i
      show Fin.succAbove (0 : Fin 3) (if stdSimplex.asOrderHom u.val i = 2 then 1 else 0) =
        stdSimplex.asOrderHom u.val i
      generalize hv : stdSimplex.asOrderHom u.val i = v at hne ⊢
      fin_cases v
      · exact absurd rfl hne
      · rfl
      · rfl
    rw [← hu]
    exact congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⟶ X ↦ m.app (op n) e) h0

/-- Pullback comparison via `exists_fixedShapeLimitCompletion`: in an ∞-topos `X`, if the
underlying cospan of a pullback square `sq₁` is a retract (in `Fun(Λ[2, 2], X).HomotopyCategory`)
of the underlying cospan of a pullback square `sq₂`, then `sq₁(0, 0)` is a retract of `sq₂(0, 0)`
in `X.HomotopyCategory`. -/
private theorem nonempty_retract_pullback_of_cospan_retract
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {sq₁ sq₂ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
    (hsq₁ : IsPullbackSquare sq₁) (hsq₂ : IsPullbackSquare sq₂)
    (hRet : Retract (diagramHomotopyObject (cospanOfSquare sq₁))
      (diagramHomotopyObject (cospanOfSquare sq₂))) :
    Nonempty (Retract
      (HomotopyCategory.mk (sq₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)))
      (HomotopyCategory.mk (sq₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)))) := by
  let K : SSet.{u + 1} := (Λ[2, 2] : SSet.{u + 1})
  have hKLim : ∀ f : K ⟶ X, ∃ c : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ X,
      simplicialJoinInr Δ[0] K ≫ c = f ∧ IsLimitDiagram c := fun f ↦
    FilteredToposCartesianSections.IsInfinityTopos.exists_limitDiagram_small hX f
  obtain ⟨s, -, -, hsR, -, -, -, -, hImage, -⟩ := exists_fixedShapeLimitCompletion hKLim
  let r := (MonoidalClosed.pre (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K)).app X
  let ev : (ihom (simplicialJoin (Δ[0] : SSet.{u + 1}) K)).obj X ⟶ X :=
    LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation _ X
      (simplicialLeftConeVertex K)
  have hEvObj (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) :
      ev.app (op ⦋0⦌) (functionSpaceVertexEquiv _ X (horn22LeftConeIsoSquare.hom ≫ sq)) =
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    have h1 : ev.app (op ⦋0⦌) (functionSpaceVertexEquiv _ X (horn22LeftConeIsoSquare.hom ≫ sq)) =
        (horn22LeftConeIsoSquare.hom ≫ sq).app (op ⦋0⦌) (simplicialLeftConeVertex K) := by
      have hMap : (SSet.const (X := (Δ[0] : SSet.{u + 1}))
            (functionSpaceVertexEquiv _ X (horn22LeftConeIsoSquare.hom ≫ sq))) ≫ ev =
          SSet.const (simplicialLeftConeVertex K) ≫ horn22LeftConeIsoSquare.hom ≫ sq := by
        dsimp only [ev, LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation]
        rw [← Category.assoc, show (SSet.const (X := (Δ[0] : SSet.{u + 1}))
              (functionSpaceVertexEquiv _ X (horn22LeftConeIsoSquare.hom ≫ sq))) ≫
            lift (SSet.const (simplicialLeftConeVertex K)) (𝟙 _) =
            lift (SSet.const (simplicialLeftConeVertex K)) (𝟙 (Δ[0] : SSet.{u + 1})) ≫
              (simplicialJoin (Δ[0] : SSet.{u + 1}) K ◁
                SSet.const (functionSpaceVertexEquiv _ X (horn22LeftConeIsoSquare.hom ≫ sq))) by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc,
              show (simplicialJoin (Δ[0] : SSet.{u + 1}) K ◁ _) ≫ fst (simplicialLeftCone K) _ =
                fst (simplicialLeftCone K) _ from whiskerLeft_fst _ _, lift_fst]
          · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc,
              show (simplicialJoin (Δ[0] : SSet.{u + 1}) K ◁ _) ≫ snd (simplicialLeftCone K) _ =
                snd (simplicialLeftCone K) _ ≫ _ from whiskerLeft_snd _ _,
              ← Category.assoc, lift_snd, Category.id_comp]]
        rw [Category.assoc]
        change lift (SSet.const (simplicialLeftConeVertex K)) (𝟙 (Δ[0] : SSet.{u + 1})) ≫
          uncurry (SSet.const (X := (Δ[0] : SSet.{u + 1}))
            (functionSpaceVertexEquiv _ X (horn22LeftConeIsoSquare.hom ≫ sq))) = _
        rw [uncurry_const_functionSpaceVertex, ← Category.assoc, lift_fst]
      have hY := congrArg SSet.yonedaEquiv hMap
      rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.const_comp, SSet.yonedaEquiv_const] at hY
    rw [h1]
    have hY := congrArg SSet.yonedaEquiv
      (show (simplicialLeftConePoint.app K ≫ horn22LeftConeIsoSquare.hom) ≫ sq =
          SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) ≫ sq from
        congrArg (· ≫ sq) horn22LeftConeIsoSquare_hom_inl_const)
    rw [Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const] at hY
    exact (SSet.yonedaEquiv_comp (simplicialLeftConePoint.app K) (horn22LeftConeIsoSquare.hom ≫ sq)).symm.trans hY
  have hIsoApex (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) (hsq : IsPullbackSquare sq) :
      Nonempty (HomotopyCategory.mk
        (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) ≅
        (mapHomotopyCategory (s ≫ ev)).obj (diagramHomotopyObject (cospanOfSquare sq))) := by
    let q := horn22LeftConeIsoSquare.hom ≫ sq
    have hqMem : limitConeObjects K X (diagramHomotopyObject q) := by
      unfold limitConeObjects diagramHomotopyObject
      change IsLimitDiagram ((functionSpaceVertexEquiv _ X).symm (functionSpaceVertexEquiv _ X q))
      rw [Equiv.symm_apply_apply]
      exact hsq
    rw [← hImage] at hqMem
    obtain ⟨z, ⟨ez⟩⟩ := hqMem
    -- `ez : (mapHomotopyCategory s).obj z ≅ diagramHomotopyObject q`
    have hsr : mapHomotopyCategory s ⋙ mapHomotopyCategory r = 𝟭 _ :=
      (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp s r).symm)).trans
        ((congrArg mapHomotopyCategory hsR).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
    have hrObj : (mapHomotopyCategory r).obj (diagramHomotopyObject q) =
        diagramHomotopyObject (cospanOfSquare sq) :=
      congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre (simplicialJoinInr Δ[0] K) q)
    let ezBase : z ≅ diagramHomotopyObject (cospanOfSquare sq) :=
      eqToIso (Functor.congr_obj hsr z).symm ≪≫
        (mapHomotopyCategory r).mapIso ez ≪≫ eqToIso hrObj
    let eCone : diagramHomotopyObject q ≅
        (mapHomotopyCategory s).obj (diagramHomotopyObject (cospanOfSquare sq)) :=
      ez.symm ≪≫ (mapHomotopyCategory s).mapIso ezBase
    have hComp : mapHomotopyCategory (s ≫ ev) = mapHomotopyCategory s ⋙ mapHomotopyCategory ev :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_comp s ev)
    exact ⟨eqToIso (congrArg HomotopyCategory.mk (hEvObj sq).symm) ≪≫
      (mapHomotopyCategory ev).mapIso eCone ≪≫
      eqToIso (Functor.congr_obj hComp (diagramHomotopyObject (cospanOfSquare sq))).symm⟩
  obtain ⟨e₁⟩ := hIsoApex sq₁ hsq₁
  obtain ⟨e₂⟩ := hIsoApex sq₂ hsq₂
  let R := hRet.map (mapHomotopyCategory (s ≫ ev))
  exact ⟨⟨e₁.hom ≫ R.i ≫ e₂.inv, e₂.hom ≫ R.r ≫ e₁.inv, by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc R.i, R.retract, Category.id_comp, Iso.hom_inv_id]⟩⟩

/-- From an adjunction `hAdj : IsQuasicategoryLeftAdjoint L R`, extract the induced adjunction
`mapHomotopyCategory L ⊣ mapHomotopyCategory R` on homotopy categories. -/
private theorem nonempty_homotopyAdjunction {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R) :
    Nonempty (mapHomotopyCategory L ⊣ mapHomotopyCategory R) :=
  hAdj.nonempty_adjunction

/-- For an adjunction `H : F ⊣ G` with `G` fully faithful, if `E` lies in the essential image of
`G`, then `F` is surjective on morphisms into `E`. -/
private theorem exists_map_eq_of_adjunction_essImage
    {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞}
    (H : F ⊣ G) (hG : G.FullyFaithful) {A E : 𝒞} {x : 𝒟} (eE : G.obj x ≅ E)
    (g : F.obj A ⟶ F.obj E) :
    ∃ u : A ⟶ E, F.map u = g := by
  have hCounitIso : IsIso (H.counit.app x) := by
    let t : x ⟶ F.obj (G.obj x) := hG.preimage (H.unit.app (G.obj x))
    have ht1 : t ≫ H.counit.app x = 𝟙 x := hG.map_injective (by
      rw [G.map_comp, hG.map_preimage, G.map_id]
      exact H.right_triangle_components x)
    have ht2 : H.counit.app x ≫ t = 𝟙 (F.obj (G.obj x)) := by
      apply (H.homEquiv (G.obj x) (F.obj (G.obj x))).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, G.map_comp, ← Category.assoc,
        H.right_triangle_components, Category.id_comp, G.map_id]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      rw [Category.comp_id]
      exact hG.map_preimage _
    exact ⟨⟨t, ht2, ht1⟩⟩
  have hUnitGxIso : IsIso (H.unit.app (G.obj x)) := by
    have hcomp : H.unit.app (G.obj x) ≫ G.map (H.counit.app x) = 𝟙 (G.obj x) :=
      H.right_triangle_components x
    have : IsIso (G.map (H.counit.app x)) := inferInstance
    exact ⟨⟨G.map (H.counit.app x), hcomp, by
      apply (cancel_mono (G.map (H.counit.app x))).1
      simp [Category.assoc, hcomp]⟩⟩
  have hUnitEIso : IsIso (H.unit.app E) := by
    have hNat : eE.hom ≫ H.unit.app E = H.unit.app (G.obj x) ≫ G.map (F.map eE.hom) :=
      (H.unit.naturality eE.hom)
    have hEq : H.unit.app E = eE.inv ≫ H.unit.app (G.obj x) ≫ G.map (F.map eE.hom) := by
      rw [← hNat, Iso.inv_hom_id_assoc]
    rw [hEq]
    infer_instance
  let u : A ⟶ E := H.homEquiv A (F.obj E) g ≫ (asIso (H.unit.app E)).inv
  refine ⟨u, (H.homEquiv A (F.obj E)).injective ?_⟩
  rw [Adjunction.homEquiv_unit]
  have hNatU : u ≫ H.unit.app E = H.unit.app A ≫ G.map (F.map u) := H.unit.naturality u
  rw [← hNatU]
  dsimp only [u]
  rw [Category.assoc]
  exact (congrArg ((H.homEquiv A (F.obj E)) g ≫ ·) (asIso (H.unit.app E)).inv_hom_id).trans
    (Category.comp_id _)

/-- Every arrow in `stronglySaturatedClosure S₀` is inverted by `L` when `L ⊣ R` has
`essImage R = localObjects S₀`. -/
private theorem isEquivalenceEdge_comp_L_of_mem_closure
    {P X : SSet.{u + 1}} [P.Quasicategory] [X.Quasicategory]
    (hPCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P)
    {L : P ⟶ X} {R : X ⟶ P} (hAdj : IsQuasicategoryLeftAdjoint L R)
    {S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ P)}
    (hS₀_loc : ∀ z, LocalEquivalences.IsLocal S₀ z ↔ essentialImageProperty R (HomotopyCategory.mk z))
    {e : (Δ[1] : SSet.{u + 1}) ⟶ P} (he : e ∈ stronglySaturatedClosure.{u + 1, u} S₀) :
    IsEquivalenceEdge (e ≫ L) := by
  have hLocEq : LocalEquivalences.IsLocalEquivalence S₀ e := by
    have hSat : LocalEquivalences.IsStronglySaturated.{u + 1, u}
        (Set.ofPred (LocalEquivalences.IsLocalEquivalence S₀)) :=
      LocalEquivalences.isStronglySaturated_isLocalEquivalence (fun _ _ d ↦ hPCol d) S₀
    have hSub : S₀ ⊆ Set.ofPred (LocalEquivalences.IsLocalEquivalence S₀) :=
      fun f hf z hz ↦ hz f hf
    exact (isLeast_stronglySaturatedClosure.{u + 1, u} S₀).2 ⟨hSat, hSub⟩ he
  refine LocalEquivalences.isEquivalenceEdge_of_isLocalEquivalence_empty fun d _ ↦ ?_
  have hRdLoc : LocalEquivalences.IsLocal S₀ (R.app (op ⦋0⦌) d) :=
    (hS₀_loc (R.app (op ⦋0⦌) d)).2 ⟨HomotopyCategory.mk d, ⟨Iso.refl _⟩⟩
  exact (SmallSetLocality.isEquivalenceEdge_representedEdge_rightAdjoint_iff hAdj e d).1
    (hLocEq (R.app (op ⦋0⦌) d) hRdLoc)

/-- In a `μ`-filtered quasicategory `D₀`, any two vertices `d₁, d₂` map into a common vertex `d`. -/
private theorem exists_upper_bound_of_isKappaFiltered
    {D₀ : SSet.{u + 1}} [D₀.Quasicategory] {μ : Cardinal.{u}}
    (hFilt : IsKappaFiltered D₀ μ) (d₁ d₂ : D₀ _⦋0⦌) :
    ∃ (d : D₀ _⦋0⦌) (_ : Edge d₁ d) (_ : Edge d₂ d), True := by
  have hSmall : HasCardinalLT ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]).N μ :=
    hasCardinalLT_N_coprod_point hFilt.2.1
  obtain ⟨g, hg⟩ := hFilt.2.2 hSmall (coprod.desc (SSet.const d₁) (SSet.const d₂))
  let d : D₀ _⦋0⦌ := g.app (op ⦋0⦌) (simplicialRightConeVertex ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0]))
  let mkLeg (j : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1}) ⨿ Δ[0]) (x : D₀ _⦋0⦌)
      (hj : j ≫ coprod.desc (SSet.const d₁) (SSet.const d₂) = SSet.const x) : Edge x d :=
    Edge.mk (SSet.yonedaEquiv
      ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map j ≫ g))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
            simplicialRightConeDiagram.app Δ[0] := by
          apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
        rw [h1, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hg]
        change SSet.yonedaEquiv ((j ≫ coprod.desc (SSet.const d₁) (SSet.const d₂))) = x
        rw [hj, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
            simplicialRightConePoint.app Δ[0] := by
          apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
        rw [h0, ← Category.assoc, simplicialRightConePoint_comp_map]
        dsimp only [d, simplicialRightConeVertex]
        rw [← SSet.yonedaEquiv_comp])
  exact ⟨d, mkLeg coprod.inl d₁ (coprod.inl_desc _ _), mkLeg coprod.inr d₂ (coprod.inr_desc _ _), trivial⟩

set_option maxHeartbeats 600000 in
/-- Build a cospan equivalence `H : Λ[2, 2] ⊗ Δ[1] ⟶ X` from `(f', g')` to `(f, g)` given
composition triangles `f' ≫ φ = f` and `g' ≫ φ = g` with `φ` an equivalence. -/
private theorem exists_cospan_iso_of_target_iso
    {X : SSet.{u + 1}} [X.Quasicategory]
    {a b z' z : X _⦋0⦌}
    (f' : Edge a z') (g' : Edge b z') (f : Edge a z) (g : Edge b z)
    (φ : Edge z' z) (hφ : IsIso (HomotopyCategory.homMk φ))
    (hf : HomotopyCategory.homMk f' ≫ HomotopyCategory.homMk φ = HomotopyCategory.homMk f)
    (hg : HomotopyCategory.homMk g' ≫ HomotopyCategory.homMk φ = HomotopyCategory.homMk g)
    (d' d : (Λ[2, 2] : SSet.{u + 1}) ⟶ X)
    (hd'1 : horn.ι 2 (1 : Fin 3) (by decide) ≫ d' = SSet.yonedaEquiv.symm f'.edge)
    (hd'0 : horn.ι 2 (0 : Fin 3) (by decide) ≫ d' = SSet.yonedaEquiv.symm g'.edge)
    (hd1 : horn.ι 2 (1 : Fin 3) (by decide) ≫ d = SSet.yonedaEquiv.symm f.edge)
    (hd0 : horn.ι 2 (0 : Fin 3) (by decide) ≫ d = SSet.yonedaEquiv.symm g.edge) :
    Nonempty (diagramHomotopyObject d' ≅ diagramHomotopyObject d) := by
  obtain ⟨Tf⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hf
  obtain ⟨Tg⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hg
  -- Monotone map `mIso : Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(0,0)↦0, (0,1)↦0, (1,0)↦1, (1,1)↦2`.
  let mIso : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[2] :=
    { app := fun ⟨n⟩ ↦ TypeCat.ofHom fun p ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦
          if stdSimplex.asOrderHom p.1 i = 0 then 0
          else if stdSimplex.asOrderHom p.2 i = 0 then 1 else 2,
          fun _ _ hij ↦ fin22_to_fin3_iso_mono ((stdSimplex.asOrderHom p.1).monotone hij)
            ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
      naturality := fun _ _ _ ↦ by ext ⟨p1, p2⟩; apply stdSimplex.ext; intro i; rfl }
  let H₀ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X := mIso ≫ SSet.yonedaEquiv.symm Tf.simplex
  let H₁ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X := mIso ≫ SSet.yonedaEquiv.symm Tg.simplex
  have h1m : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ mIso =
      stdSimplex.δ (0 : Fin 3) := by
    ext ⟨n⟩ e; apply stdSimplex.ext; intro i
    show (if (1 : Fin 2) = 0 then (0 : Fin 3) else if stdSimplex.asOrderHom e i = 0 then 1 else 2) =
      Fin.succAbove (0 : Fin 3) (stdSimplex.asOrderHom e i)
    generalize hv : stdSimplex.asOrderHom e i = v; fin_cases v <;> decide
  have hAgree : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H₀ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H₁ := by
    dsimp only [H₀, H₁]
    rw [← Category.assoc, ← Category.assoc, h1m,
      stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, Tf.d₀, Tg.d₀]
  let H : (Λ[2, 2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X := horn22ProdGlue H₀ H₁ hAgree
  have hι0m : SSet.ι₀ ≫ mIso = stdSimplex.δ (2 : Fin 3) := by
    ext ⟨n⟩ e; apply stdSimplex.ext; intro i
    show (if stdSimplex.asOrderHom e i = 0 then (0 : Fin 3) else if (0 : Fin 2) = 0 then 1 else 2) =
      Fin.succAbove (2 : Fin 3) (stdSimplex.asOrderHom e i)
    generalize hv : stdSimplex.asOrderHom e i = v; fin_cases v <;> decide
  have hι1m : SSet.ι₁ ≫ mIso = stdSimplex.δ (1 : Fin 3) := by
    ext ⟨n⟩ e; apply stdSimplex.ext; intro i
    show (if stdSimplex.asOrderHom e i = 0 then (0 : Fin 3) else if (1 : Fin 2) = 0 then 1 else 2) =
      Fin.succAbove (1 : Fin 3) (stdSimplex.asOrderHom e i)
    generalize hv : stdSimplex.asOrderHom e i = v; fin_cases v <;> decide
  have hH0 : SSet.ι₀ ≫ H = d' := by
    apply horn22_hom_ext
    · rw [← Category.assoc, show horn.ι 2 1 _ ≫ SSet.ι₀ = SSet.ι₀ ≫ (horn.ι 2 1 _ ▷ Δ[1]) from rfl,
        Category.assoc, horn22ProdGlue_ι₁, hd'1]
      dsimp only [H₀]; rw [← Category.assoc, hι0m, stdSimplex.δ_comp_yonedaEquiv_symm, Tf.d₂]
    · rw [← Category.assoc, show horn.ι 2 0 _ ≫ SSet.ι₀ = SSet.ι₀ ≫ (horn.ι 2 0 _ ▷ Δ[1]) from rfl,
        Category.assoc, horn22ProdGlue_ι₀, hd'0]
      dsimp only [H₁]; rw [← Category.assoc, hι0m, stdSimplex.δ_comp_yonedaEquiv_symm, Tg.d₂]
  have hH1 : SSet.ι₁ ≫ H = d := by
    apply horn22_hom_ext
    · rw [← Category.assoc, show horn.ι 2 1 _ ≫ SSet.ι₁ = SSet.ι₁ ≫ (horn.ι 2 1 _ ▷ Δ[1]) from rfl,
        Category.assoc, horn22ProdGlue_ι₁, hd1]
      dsimp only [H₀]; rw [← Category.assoc, hι1m, stdSimplex.δ_comp_yonedaEquiv_symm, Tf.d₁]
    · rw [← Category.assoc, show horn.ι 2 0 _ ≫ SSet.ι₁ = SSet.ι₁ ≫ (horn.ι 2 0 _ ▷ Δ[1]) from rfl,
        Category.assoc, horn22ProdGlue_ι₀, hd0]
      dsimp only [H₁]; rw [← Category.assoc, hι1m, stdSimplex.δ_comp_yonedaEquiv_symm, Tg.d₁]
  have hIsoEdge : IsEquivalenceEdge (curry H) := by
    rw [isEquivalenceEdge_iff_pointwise, uncurry_curry]
    intro v
    have hv : v.val = stdSimplex.obj₀Equiv.symm 0 ∨
        v.val = stdSimplex.obj₀Equiv.symm 1 ∨ v.val = stdSimplex.obj₀Equiv.symm 2 := by
      obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective v.val
      fin_cases k
      · left; exact hk.symm
      · right; left; exact hk.symm
      · right; right; exact hk.symm
    have h0m : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ mIso =
        SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
      ext ⟨n⟩ e; apply stdSimplex.ext; intro i; rfl
    rcases hv with hv0 | hv1 | hv2
    · have hvEq : (SSet.const (X := (Δ[1] : SSet.{u + 1})) v) =
          SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
            horn.ι 2 (1 : Fin 3) (by decide) := by
        rw [SSet.const_comp]; congr 1
        apply Subtype.ext; rw [hv0]; apply stdSimplex.ext; intro i; fin_cases i; rfl
      have hEdge : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H = SSet.const a := by
        rw [hvEq, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ horn.ι 2 (1 : Fin 3) (by decide)) (𝟙 Δ[1]) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ (horn.ι 2 (1 : Fin 3) (by decide) ▷ Δ[1]) from by
              apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, horn22ProdGlue_ι₁]
        dsimp only [H₀]
        rw [← Category.assoc, h0m, SSet.const_comp]
        have hSrc : (SSet.yonedaEquiv.symm Tf.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
          have h1 := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv m)
            (show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm Tf.simplex =
              SSet.const a by
                rw [stdSimplex.δ_comp_yonedaEquiv_symm, Tf.d₂, stdSimplex.δ_comp_yonedaEquiv_symm,
                  f'.src_eq, SSet.yonedaEquiv_symm_zero])
          rw [SSet.yonedaEquiv_const] at h1
          exact (by
            have h00 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                stdSimplex.δ (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
            rw [← Category.assoc, h00, SSet.const_comp, SSet.yonedaEquiv_const] at h1
            exact h1)
        rw [hSrc]
      rw [hEdge]
      change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (SSet.const a))))
      have heq : (Edge.mk' (SSet.yonedaEquiv (SSet.const a : (Δ[1] : SSet.{u + 1}) ⟶ X))).edge =
          (Edge.id a).edge := yonedaEquiv_const_one a
      exact isIso_homMk_of_edge_eq _ _ heq.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
    · have hvEq : (SSet.const (X := (Δ[1] : SSet.{u + 1})) v) =
          SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
            horn.ι 2 (0 : Fin 3) (by decide) := by
        rw [SSet.const_comp]; congr 1
        apply Subtype.ext; rw [hv1]; apply stdSimplex.ext; intro i; fin_cases i; rfl
      have hEdge : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H = SSet.const b := by
        rw [hvEq, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ horn.ι 2 (0 : Fin 3) (by decide)) (𝟙 Δ[1]) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ (horn.ι 2 (0 : Fin 3) (by decide) ▷ Δ[1]) from by
              apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, horn22ProdGlue_ι₀]
        dsimp only [H₁]
        rw [← Category.assoc, h0m, SSet.const_comp]
        have hSrc : (SSet.yonedaEquiv.symm Tg.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = b := by
          have h1 := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv m)
            (show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm Tg.simplex =
              SSet.const b by
                rw [stdSimplex.δ_comp_yonedaEquiv_symm, Tg.d₂, stdSimplex.δ_comp_yonedaEquiv_symm,
                  g'.src_eq, SSet.yonedaEquiv_symm_zero])
          rw [SSet.yonedaEquiv_const] at h1
          exact (by
            have h00 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                stdSimplex.δ (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
            rw [← Category.assoc, h00, SSet.const_comp, SSet.yonedaEquiv_const] at h1
            exact h1)
        rw [hSrc]
      rw [hEdge]
      change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (SSet.const b))))
      have heq : (Edge.mk' (SSet.yonedaEquiv (SSet.const b : (Δ[1] : SSet.{u + 1}) ⟶ X))).edge =
          (Edge.id b).edge := yonedaEquiv_const_one b
      exact isIso_homMk_of_edge_eq _ _ heq.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
    · have hvEq : (SSet.const (X := (Δ[1] : SSet.{u + 1})) v) =
          SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
            horn.ι 2 (1 : Fin 3) (by decide) := by
        rw [SSet.const_comp]; congr 1
        apply Subtype.ext; rw [hv2]; apply stdSimplex.ext; intro i; fin_cases i; rfl
      have hEdge : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H =
          SSet.yonedaEquiv.symm φ.edge := by
        rw [hvEq, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ horn.ι 2 (1 : Fin 3) (by decide)) (𝟙 Δ[1]) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ (horn.ι 2 (1 : Fin 3) (by decide) ▷ Δ[1]) from by
              apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, horn22ProdGlue_ι₁]
        dsimp only [H₀]
        rw [← Category.assoc, h1m, stdSimplex.δ_comp_yonedaEquiv_symm, Tf.d₀]
      rw [hEdge]
      change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm φ.edge))))
      have heq : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm φ.edge))).edge = φ.edge :=
        Equiv.apply_symm_apply _ _
      exact isIso_homMk_of_edge_eq _ _ heq.symm hφ
  let eEdge : Edge (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d')
      (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d) :=
    Edge.mk (SSet.yonedaEquiv (curry H))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, SSet.yonedaEquiv_symm_zero,
          uncurry_const_functionSpaceVertex, ← hH0]
        ext ⟨n⟩ ⟨u, z⟩
        change H.app (op n) (u, (stdSimplex.δ (1 : Fin 2)).app (op n) z) =
          H.app (op n) (u, (SSet.const (stdSimplex.obj₀Equiv.symm 0)).app (op n) u)
        exact congrArg (H.app (op n)) (Prod.ext rfl (by
          apply stdSimplex.ext; intro i
          show Fin.succAbove (1 : Fin 2) (stdSimplex.asOrderHom z i) = 0
          rw [Fin.eq_zero (stdSimplex.asOrderHom z i)]; rfl)))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, SSet.yonedaEquiv_symm_zero,
          uncurry_const_functionSpaceVertex, ← hH1]
        ext ⟨n⟩ ⟨u, z⟩
        change H.app (op n) (u, (stdSimplex.δ (0 : Fin 2)).app (op n) z) =
          H.app (op n) (u, (SSet.const (stdSimplex.obj₀Equiv.symm 1)).app (op n) u)
        exact congrArg (H.app (op n)) (Prod.ext rfl (by
          apply stdSimplex.ext; intro i
          show Fin.succAbove (0 : Fin 2) (stdSimplex.asOrderHom z i) = 1
          rw [Fin.eq_zero (stdSimplex.asOrderHom z i)]; rfl)))
  have hIsoHom : IsIso (HomotopyCategory.homMk eEdge) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (curry H))) eEdge rfl hIsoEdge
  exact ⟨asIso (HomotopyCategory.homMk eEdge)⟩

/-! ### Section 5: Cospan retracts, universal colimit descent, and main theorem -/

set_option maxHeartbeats 600000 in
/-- Pullback retract stability in the target corner `Z`: if `Z` is a retract of `Z'` in
`X.HomotopyCategory`, then for any pullback square `sq` with cospan `A ⟶ Z ⟵ B`, there is a
pullback square `sq'` with cospan `A ⟶ Z' ⟵ B` whose pullback `sq'(0, 0)` has `sq(0, 0)` as a
retract. -/
private theorem exists_pullback_retract_target
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) (hsq : IsPullbackSquare sq)
    {Z' : X _⦋0⦌}
    (hRetZ : Retract
      (HomotopyCategory.mk (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)))
      (HomotopyCategory.mk Z')) :
    ∃ sq' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X,
      IsPullbackSquare sq' ∧
      sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) ∧
      sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) ∧
      sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) = Z' ∧
      Nonempty (Retract
        (HomotopyCategory.mk (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)))
        (HomotopyCategory.mk (sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)))) := by
  let A := sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
  let B := sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)
  let Z := sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨iEdge, hiEdge⟩ := exists_edge_of_homotopyCategory_hom hRetZ.i
  obtain ⟨rEdge, hrEdge⟩ := exists_edge_of_homotopyCategory_hom hRetZ.r
  have hir : HomotopyCategory.homMk iEdge ≫ HomotopyCategory.homMk rEdge =
      HomotopyCategory.homMk (Edge.id Z) := by
    rw [hiEdge, hrEdge, hRetZ.retract, HomotopyCategory.homMk_id]
  obtain ⟨σZ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hir
  let d := cospanOfSquare sq
  let fMap : (Δ[1] : SSet.{u + 1}) ⟶ X := horn.ι 2 (1 : Fin 3) (by decide) ≫ d
  let gMap : (Δ[1] : SSet.{u + 1}) ⟶ X := horn.ι 2 (0 : Fin 3) (by decide) ≫ d
  have hfSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ fMap) = A := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) =
        SSet.const (⟨stdSimplex.obj₀Equiv.symm 0, mem_horn22_vertex 0⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    dsimp only [fMap, d, cospanOfSquare]
    rw [← Category.assoc, h0, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 0)
  have hfTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ fMap) = Z := by
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) =
        SSet.const (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    dsimp only [fMap, d, cospanOfSquare]
    rw [← Category.assoc, h2, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 2)
  have hgSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ gMap) = B := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (0 : Fin 3) (by decide) =
        SSet.const (⟨stdSimplex.obj₀Equiv.symm 1, mem_horn22_vertex 1⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    dsimp only [gMap, d, cospanOfSquare]
    rw [← Category.assoc, h1, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 1)
  have hgTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ gMap) = Z := by
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ horn.ι 2 (0 : Fin 3) (by decide) =
        SSet.const (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    dsimp only [gMap, d, cospanOfSquare]
    rw [← Category.assoc, h2, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 2)
  -- Helper: given an edge `e : U ⟶ Z`, fill `Λ[3, 1]` to obtain `τ : Δ[3] ⟶ X` with
  -- `δ₀ τ = σZ`, `δ₂ τ = σ₁ e`.
  have mkTet (U : X _⦋0⦌) (e : Edge U Z) :
      ∃ τ : (Δ[3] : SSet.{u + 1}) ⟶ X,
        stdSimplex.δ (0 : Fin 4) ≫ τ = SSet.yonedaEquiv.symm σZ.simplex ∧
        stdSimplex.δ (2 : Fin 4) ≫ τ = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge := by
    obtain ⟨e', he'⟩ := exists_edge_of_homotopyCategory_hom
      (HomotopyCategory.homMk e ≫ HomotopyCategory.homMk iEdge)
    obtain ⟨Tcomp⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he'.symm
    let f₀ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm σZ.simplex
    let f₂ : (Δ[2] : SSet.{u + 1}) ⟶ X := stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge
    let f₃ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm Tcomp.simplex
    have h₁₂ : stdSimplex.δ (2 : Fin 3) ≫ f₀ = stdSimplex.δ (0 : Fin 3) ≫ f₃ := by
      dsimp only [f₀, f₃]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, σZ.d₂, Tcomp.d₀]
    have h₁₃ : stdSimplex.δ (1 : Fin 3) ≫ f₀ = stdSimplex.δ (0 : Fin 3) ≫ f₂ := by
      dsimp only [f₀, f₂]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σZ.d₁, ← Category.assoc]
      have hδσ : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫
          stdSimplex.σ (1 : Fin 2) = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [hδσ, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
        stdSimplex.σ_comp_yonedaEquiv_symm]; rfl
    have h₂₃ : stdSimplex.δ (2 : Fin 3) ≫ f₂ = stdSimplex.δ (2 : Fin 3) ≫ f₃ := by
      dsimp only [f₂, f₃]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, Tcomp.d₂, ← Category.assoc]
      have hδσ : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫
          stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [hδσ, Category.id_comp]
    obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling
      (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < Fin.last 3)
      (horn₃₁.desc f₀ f₂ f₃ h₁₂ h₁₃ h₂₃)
    refine ⟨τ, ?_, ?_⟩
    · have h0 := congrArg (horn₃₁.ι₀ ≫ ·) hτ
      rw [horn₃₁.ι₀_desc, ← Category.assoc, SSet.horn.ι_ι] at h0
      exact h0.symm
    · have h2 := congrArg (horn₃₁.ι₂ ≫ ·) hτ
      rw [horn₃₁.ι₂_desc, ← Category.assoc, SSet.horn.ι_ι] at h2
      exact h2.symm
  let fEdge : Edge A Z := Edge.mk (SSet.yonedaEquiv fMap)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hfSrc])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hfTgt])
  let gEdge : Edge B Z := Edge.mk (SSet.yonedaEquiv gMap)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hgSrc])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hgTgt])
  obtain ⟨τf, hτf0, hτf2⟩ := mkTet A fEdge
  obtain ⟨τg, hτg0, hτg2⟩ := mkTet B gEdge
  -- Monotone map `mRetZ : Δ[1] ⊗ Δ[2] ⟶ Δ[3]` sending `(0, j) ↦ 0` and `(1, j) ↦ j + 1`.
  let mRetZ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ Δ[3] :=
    { app := fun ⟨n⟩ ↦ TypeCat.ofHom fun p ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦
          if stdSimplex.asOrderHom p.1 i = 0 then 0 else (stdSimplex.asOrderHom p.2 i).succ,
          fun _ _ hij ↦ fin23_to_fin4_retZ_mono ((stdSimplex.asOrderHom p.1).monotone hij)
            ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
      naturality := fun _ _ _ ↦ by ext ⟨p1, p2⟩; apply stdSimplex.ext; intro i; rfl }
  have h1mZ : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ mRetZ =
      stdSimplex.δ (0 : Fin 4) := by
    ext ⟨n⟩ e; apply stdSimplex.ext; intro i
    show (if (1 : Fin 2) = 0 then (0 : Fin 4) else (stdSimplex.asOrderHom e i).succ) =
      Fin.succAbove (0 : Fin 4) (stdSimplex.asOrderHom e i)
    generalize hv : stdSimplex.asOrderHom e i = v; fin_cases v <;> decide
  let H₀ := mRetZ ≫ τf
  let H₁ := mRetZ ≫ τg
  have hAgree : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ H₀ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ H₁ := by
    dsimp only [H₀, H₁]
    rw [← Category.assoc, ← Category.assoc, h1mZ, hτf0, hτg0]
  let H : (Λ[2, 2] : SSet.{u + 1}) ⊗ Δ[2] ⟶ X := horn22ProdGlue H₀ H₁ hAgree
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Λ[2, 2] : SSet.{u + 1})).obj X := curry H
  -- Factor `((Δ[1]) ◁ δ₁) ≫ mRetZ` through `δ₂ : Δ[2] ⟶ Δ[3]` so `δ₁ ≫ σ` is the identity edge on `d`.
  let mRetZ1 : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[2] :=
    { app := fun ⟨n⟩ ↦ TypeCat.ofHom fun p ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦
          if stdSimplex.asOrderHom p.1 i = 0 then 0
          else if stdSimplex.asOrderHom p.2 i = 0 then 1 else 2,
          fun _ _ hij ↦ fin22_to_fin3_iso_mono ((stdSimplex.asOrderHom p.1).monotone hij)
            ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
      naturality := fun _ _ _ ↦ by ext ⟨p1, p2⟩; apply stdSimplex.ext; intro i; rfl }
  have hmZ1 : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ mRetZ =
      mRetZ1 ≫ stdSimplex.δ (2 : Fin 4) := by
    ext ⟨n⟩ ⟨p1, p2⟩; apply stdSimplex.ext; intro i
    show (if stdSimplex.asOrderHom p1 i = 0 then (0 : Fin 4)
        else (Fin.succAbove (1 : Fin 3) (stdSimplex.asOrderHom p2 i)).succ) =
      Fin.succAbove (2 : Fin 4) (if stdSimplex.asOrderHom p1 i = 0 then 0
        else if stdSimplex.asOrderHom p2 i = 0 then 1 else 2)
    generalize hv1 : stdSimplex.asOrderHom p1 i = v1
    generalize hv2 : stdSimplex.asOrderHom p2 i = v2
    fin_cases v1 <;> fin_cases v2 <;> decide
  have hmZ1σ : mRetZ1 ≫ stdSimplex.σ (1 : Fin 2) = fst (Δ[1] : SSet.{u + 1}) Δ[1] := by
    ext ⟨n⟩ ⟨p1, p2⟩; apply stdSimplex.ext; intro i
    show Fin.predAbove (1 : Fin 2) (if stdSimplex.asOrderHom p1 i = 0 then 0
        else if stdSimplex.asOrderHom p2 i = 0 then 1 else 2) = stdSimplex.asOrderHom p1 i
    generalize hv1 : stdSimplex.asOrderHom p1 i = v1
    generalize hv2 : stdSimplex.asOrderHom p2 i = v2
    fin_cases v1 <;> fin_cases v2 <;> decide
  have hδ1σ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      SSet.const (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hRhs : uncurry (SSet.const (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d) :
        (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Λ[2, 2] : SSet.{u + 1})).obj X) =
        fst (Λ[2, 2] : SSet.{u + 1}) Δ[1] ≫ d := by
      have h := uncurry_functionSpaceDiagramPoint d (Δ[1] : SSet.{u + 1})
      exact h
    rw [hRhs]
    -- Check equality after precomposing with `horn.ι 2 1 ▷ Δ[1]` and `horn.ι 2 0 ▷ Δ[1]`.
    ext ⟨n⟩ ⟨u, t⟩
    have hEq (k : Fin 3) (hk : k ≠ 2) (hMap : (horn.ι 2 k hk ▷ Δ[1]) ≫ (((Λ[2, 2] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ H) =
        fst Δ[1] Δ[1] ≫ (horn.ι 2 k hk ≫ d)) :
        ∀ (e : (Δ[1] : SSet.{u + 1}) _⦋n.len⦌), (horn.ι 2 k hk).app (op n) e = u →
          (((Λ[2, 2] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ H).app (op n) (u, t) =
            (fst (Λ[2, 2] : SSet.{u + 1}) Δ[1] ≫ d).app (op n) (u, t) := by
      intro e he
      rw [← he]
      exact congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X ↦ m.app (op n) (e, t)) hMap
    have hExch (k : Fin 3) (hk : k ≠ 2) :
        (horn.ι 2 k hk ▷ (Δ[1] : SSet.{u + 1})) ≫ ((Λ[2, 2] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) =
        ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ (horn.ι 2 k hk ▷ (Δ[2] : SSet.{u + 1})) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    have hMap1 : (horn.ι 2 (1 : Fin 3) (by decide) ▷ Δ[1]) ≫
        (((Λ[2, 2] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ H) =
        fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ (horn.ι 2 (1 : Fin 3) (by decide) ≫ d) := by
      rw [← Category.assoc, hExch 1 (by decide), Category.assoc, horn22ProdGlue_ι₁]
      dsimp only [H₀]
      rw [← Category.assoc, hmZ1, Category.assoc, hτf2, ← Category.assoc, hmZ1σ]
      exact congrArg (fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ ·) (Equiv.symm_apply_apply SSet.yonedaEquiv fMap)
    have hMap0 : (horn.ι 2 (0 : Fin 3) (by decide) ▷ Δ[1]) ≫
        (((Λ[2, 2] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ H) =
        fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ (horn.ι 2 (0 : Fin 3) (by decide) ≫ d) := by
      rw [← Category.assoc, hExch 0 (by decide), Category.assoc, horn22ProdGlue_ι₀]
      dsimp only [H₁]
      rw [← Category.assoc, hmZ1, Category.assoc, hτg2, ← Category.assoc, hmZ1σ]
      exact congrArg (fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ ·) (Equiv.symm_apply_apply SSet.yonedaEquiv gMap)
    rcases horn22_simplex_avoids u with hAv1 | hAv0
    · let e : (Δ[1] : SSet.{u + 1}) _⦋n.len⦌ :=
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ if stdSimplex.asOrderHom u.val i = 0 then 0 else 1, fun _ _ hij ↦
            fin3_to_fin2_0_mono ((stdSimplex.asOrderHom u.val).monotone hij)⟩)
      exact hEq 1 (by decide) hMap1 e (by
        apply Subtype.ext; apply stdSimplex.ext; intro i
        have hne := hAv1 i
        show Fin.succAbove (1 : Fin 3) (if stdSimplex.asOrderHom u.val i = 0 then 0 else 1) =
          stdSimplex.asOrderHom u.val i
        generalize hv : stdSimplex.asOrderHom u.val i = v at hne ⊢
        fin_cases v
        · rfl
        · exact absurd rfl hne
        · rfl)
    · let e : (Δ[1] : SSet.{u + 1}) _⦋n.len⦌ :=
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ if stdSimplex.asOrderHom u.val i = 2 then 1 else 0, fun _ _ hij ↦
            fin3_to_fin2_1_mono ((stdSimplex.asOrderHom u.val).monotone hij)⟩)
      exact hEq 0 (by decide) hMap0 e (by
        apply Subtype.ext; apply stdSimplex.ext; intro i
        have hne := hAv0 i
        show Fin.succAbove (0 : Fin 3) (if stdSimplex.asOrderHom u.val i = 2 then 1 else 0) =
          stdSimplex.asOrderHom u.val i
        generalize hv : stdSimplex.asOrderHom u.val i = v at hne ⊢
        fin_cases v
        · exact absurd rfl hne
        · rfl
        · rfl)
  -- Vertex 1 of `σ` is the cospan `d' : Λ[2, 2] ⟶ X` with corners `A, B, Z'`.
  let d' : (Λ[2, 2] : SSet.{u + 1}) ⟶ X :=
    (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X).symm
      (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  have hd'Eq : d' = lift (𝟙 (Λ[2, 2] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ≫ H := by
    apply (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have hL : uncurry (SSet.yonedaEquiv.symm (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 3)))) =
        ((Λ[2, 2] : SSet.{u + 1}) ◁ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ≫ H := by
      rw [← uncurry_curry H, ← uncurry_natural_left]
      exact congrArg uncurry
        ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) σ).symm)
    rw [hL, SSet.yonedaEquiv_symm_zero, uncurry_const_functionSpaceVertex]
    ext ⟨n⟩ ⟨u, z⟩
    change H.app (op n) (u, (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))).app (op n) z) =
      H.app (op n) (u, (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))).app (op n) u)
    congr 1
  -- Form a pullback square `sq'` on `d'`!
  obtain ⟨q', hq'Base, hq'Lim⟩ := FilteredToposCartesianSections.IsInfinityTopos.exists_limitDiagram_small hX d'
  let sq' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X := horn22LeftConeIsoSquare.inv ≫ q'
  have hsq' : IsPullbackSquare sq' := by
    rw [IsPullbackSquare, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]; exact hq'Lim
  have hcospan' : cospanOfSquare sq' = d' := by
    dsimp only [cospanOfSquare, sq']
    rw [← Category.assoc _ horn22LeftConeIsoSquare.inv, Iso.hom_inv_id, Category.id_comp]
    exact hq'Base
  -- Check the 3 corners of `sq'` (`A, B, Z'`).
  have hCorner (k : Fin 3) :
      sq'.app (op ⦋0⦌) ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm k, mem_horn22_vertex k⟩) =
      d'.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, mem_horn22_vertex k⟩ :=
    congrArg (fun m : (Λ[2, 2] : SSet.{u + 1}) ⟶ X ↦
      m.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, mem_horn22_vertex k⟩) hcospan'
  have hsq'10 : sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) = A := by
    rw [← horn22LeftConeIsoSquare_hom_vertex0, hCorner 0, hd'Eq]
    have hv : (⟨stdSimplex.obj₀Equiv.symm 0, mem_horn22_vertex 0⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) =
        (horn.ι 2 (1 : Fin 3) (by decide)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    change H.app (op ⦋0⦌) (⟨stdSimplex.obj₀Equiv.symm 0, _⟩, stdSimplex.obj₀Equiv.symm 1) = A
    rw [hv]
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ X ↦
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))
      (horn22ProdGlue_ι₁ H₀ H₁ hAgree)
    change H.app (op ⦋0⦌) ((horn.ι 2 1 _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
      stdSimplex.obj₀Equiv.symm 1) = τf.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) at h1
    rw [h1]
    have h00 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 4)) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h2 := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv m)
      (calc (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) ≫ τf
          = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ τf := by
              rw [h00, Category.assoc, Category.assoc]
        _ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ fMap := by
              rw [hτf2]; exact congrArg (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ ·)
                (Equiv.symm_apply_apply SSet.yonedaEquiv fMap)
        _ = stdSimplex.δ (1 : Fin 2) ≫ fMap := by
              rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)),
                show (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ by
                  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl,
                Category.id_comp])
    rw [SSet.const_comp, SSet.yonedaEquiv_const, hfSrc] at h2
    exact h2
  have hsq'01 : sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) = B := by
    rw [← horn22LeftConeIsoSquare_hom_vertex1, hCorner 1, hd'Eq]
    have hv : (⟨stdSimplex.obj₀Equiv.symm 1, mem_horn22_vertex 1⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) =
        (horn.ι 2 (0 : Fin 3) (by decide)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    change H.app (op ⦋0⦌) (⟨stdSimplex.obj₀Equiv.symm 1, _⟩, stdSimplex.obj₀Equiv.symm 1) = B
    rw [hv]
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ X ↦
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))
      (horn22ProdGlue_ι₀ H₀ H₁ hAgree)
    change H.app (op ⦋0⦌) ((horn.ι 2 0 _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
      stdSimplex.obj₀Equiv.symm 1) = τg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) at h1
    rw [h1]
    have h00 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 4)) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h2 := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv m)
      (calc (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) ≫ τg
          = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) ≫ τg := by
              rw [h00, Category.assoc, Category.assoc]
        _ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ gMap := by
              rw [hτg2]; exact congrArg (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ ·)
                (Equiv.symm_apply_apply SSet.yonedaEquiv gMap)
        _ = stdSimplex.δ (1 : Fin 2) ≫ gMap := by
              rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)),
                show (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ by
                  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl,
                Category.id_comp])
    rw [SSet.const_comp, SSet.yonedaEquiv_const, hgSrc] at h2
    exact h2
  have hsq'11 : sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) = Z' := by
    rw [← horn22LeftConeIsoSquare_hom_vertex2, hCorner 2, hd'Eq]
    have hv : (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) =
        (horn.ι 2 (1 : Fin 3) (by decide)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    change H.app (op ⦋0⦌) (⟨stdSimplex.obj₀Equiv.symm 2, _⟩, stdSimplex.obj₀Equiv.symm 1) = Z'
    rw [hv]
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ X ↦
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1))
      (horn22ProdGlue_ι₁ H₀ H₁ hAgree)
    change H.app (op ⦋0⦌) ((horn.ι 2 1 _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1),
      stdSimplex.obj₀Equiv.symm 1) = τf.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) at h1
    rw [h1]
    have h20 : SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 4)) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h2 := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv m)
      (calc (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) ≫ τf
          = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ τf := by
              rw [h20, Category.assoc, Category.assoc]
        _ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σZ.simplex := by
              rw [hτf0]
        _ = SSet.yonedaEquiv.symm Z' := by
              rw [stdSimplex.δ_comp_yonedaEquiv_symm, σZ.d₂, stdSimplex.δ_comp_yonedaEquiv_symm,
                iEdge.tgt_eq]; rfl)
    rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h2
    exact h2
  -- Extract `Retract (diagramHomotopyObject d) (diagramHomotopyObject d')` from `σ`!
  let v₀ := functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d
  let v₁ := functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d'
  have hv₁ : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁ :=
    (Equiv.apply_symm_apply _ _).symm
  have hv₀ : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀ := by
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Λ[2, 2] : SSet.{u + 1})).obj X ↦
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m)) hδ1σ
    rw [SSet.comp_const, SSet.yonedaEquiv_const, ← Category.assoc] at h1
    have h01 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (1 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [h01, SSet.const_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  have hv₂ : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) = v₀ := by
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Λ[2, 2] : SSet.{u + 1})).obj X ↦
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)) hδ1σ
    rw [SSet.comp_const, SSet.yonedaEquiv_const, ← Category.assoc] at h1
    have h02 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (1 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [h02, SSet.const_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  let e01 : Edge v₀ v₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          stdSimplex.δ (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const, hv₀])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          stdSimplex.δ (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const, hv₁])
  let e12 : Edge v₁ v₀ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          stdSimplex.δ (0 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const, hv₁])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          stdSimplex.δ (0 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const, hv₂])
  let hComp : Edge.CompStruct e01 e12 (Edge.id v₀) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hδ1σ, yonedaEquiv_const_one])
  let hRetCospan : Retract (diagramHomotopyObject (cospanOfSquare sq))
      (diagramHomotopyObject (cospanOfSquare sq')) := by
    rw [hcospan']
    exact ⟨HomotopyCategory.homMk e01, HomotopyCategory.homMk e12,
      (HomotopyCategory.homMk_comp_homMk hComp).trans (HomotopyCategory.homMk_id v₀)⟩
  exact ⟨sq', hsq', hsq'10, hsq'01, hsq'11,
    nonempty_retract_pullback_of_cospan_retract hX hsq hsq' hRetCospan⟩

set_option maxHeartbeats 600000 in
/-- Pullback retract stability in the left corner `A`: if `A` is a retract of `A'` in
`X.HomotopyCategory`, then for any pullback square `sq` with cospan `A ⟶ Z ⟵ B`, there is a
pullback square `sq'` with cospan `A' ⟶ Z ⟵ B` whose pullback `sq'(0, 0)` has `sq(0, 0)` as a
retract. -/
private theorem exists_pullback_retract_left
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) (hsq : IsPullbackSquare sq)
    {A' : X _⦋0⦌}
    (hRetA : Retract
      (HomotopyCategory.mk (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)))
      (HomotopyCategory.mk A')) :
    ∃ sq' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X,
      IsPullbackSquare sq' ∧
      sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) = A' ∧
      sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) ∧
      sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) ∧
      Nonempty (Retract
        (HomotopyCategory.mk (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)))
        (HomotopyCategory.mk (sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)))) := by
  let A := sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
  let B := sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)
  let Z := sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨iEdge, hiEdge⟩ := exists_edge_of_homotopyCategory_hom hRetA.i
  obtain ⟨rEdge, hrEdge⟩ := exists_edge_of_homotopyCategory_hom hRetA.r
  have hir : HomotopyCategory.homMk iEdge ≫ HomotopyCategory.homMk rEdge =
      HomotopyCategory.homMk (Edge.id A) := by
    rw [hiEdge, hrEdge, hRetA.retract, HomotopyCategory.homMk_id]
  obtain ⟨σA⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hir
  let d := cospanOfSquare sq
  let fMap : (Δ[1] : SSet.{u + 1}) ⟶ X := horn.ι 2 (1 : Fin 3) (by decide) ≫ d
  let gMap : (Δ[1] : SSet.{u + 1}) ⟶ X := horn.ι 2 (0 : Fin 3) (by decide) ≫ d
  have hfSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ fMap) = A := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) =
        SSet.const (⟨stdSimplex.obj₀Equiv.symm 0, mem_horn22_vertex 0⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    dsimp only [fMap, d, cospanOfSquare]
    rw [← Category.assoc, h0, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 0)
  have hfTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ fMap) = Z := by
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) =
        SSet.const (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    dsimp only [fMap, d, cospanOfSquare]
    rw [← Category.assoc, h2, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 2)
  have hgSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ gMap) = B := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (0 : Fin 3) (by decide) =
        SSet.const (⟨stdSimplex.obj₀Equiv.symm 1, mem_horn22_vertex 1⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    dsimp only [gMap, d, cospanOfSquare]
    rw [← Category.assoc, h1, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 1)
  have hgTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ gMap) = Z := by
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ horn.ι 2 (0 : Fin 3) (by decide) =
        SSet.const (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    dsimp only [gMap, d, cospanOfSquare]
    rw [← Category.assoc, h2, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 2)
  let fEdge : Edge A Z := Edge.mk (SSet.yonedaEquiv fMap)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hfSrc])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hfTgt])
  -- Fill `Λ[3, 2]` with `f₀ = comp(rEdge, fEdge)`, `f₁ = σ₀ ≫ fMap`, `f₃ = σA`.
  obtain ⟨rfEdge, hrfEdge⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk rEdge ≫ HomotopyCategory.homMk fEdge)
  obtain ⟨Tcomp⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hrfEdge.symm
  let f₀ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm Tcomp.simplex
  let f₁ : (Δ[2] : SSet.{u + 1}) ⟶ X := stdSimplex.σ (0 : Fin 2) ≫ fMap
  let f₃ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm σA.simplex
  have h₀₂ : stdSimplex.δ (2 : Fin 3) ≫ f₁ = stdSimplex.δ (1 : Fin 3) ≫ f₃ := by
    dsimp only [f₁, f₃]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σA.d₁, ← Category.assoc]
    have hδσ : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫
        stdSimplex.σ (0 : Fin 2) = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hδσ, Category.assoc]
    have hA : stdSimplex.δ (1 : Fin 2) ≫ fMap = SSet.yonedaEquiv.symm A := by
      rw [← hfSrc, Equiv.symm_apply_apply]
    rw [hA, stdSimplex.σ_comp_yonedaEquiv_symm]; rfl
  have h₁₂ : stdSimplex.δ (2 : Fin 3) ≫ f₀ = stdSimplex.δ (0 : Fin 3) ≫ f₃ := by
    dsimp only [f₀, f₃]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, Tcomp.d₂, σA.d₀]
  have h₂₃ : stdSimplex.δ (0 : Fin 3) ≫ f₀ = stdSimplex.δ (0 : Fin 3) ≫ f₁ := by
    dsimp only [f₀, f₁]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Tcomp.d₀, ← Category.assoc]
    have hδσ : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫
        stdSimplex.σ (0 : Fin 2) = 𝟙 _ := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hδσ, Category.id_comp]; exact Equiv.symm_apply_apply SSet.yonedaEquiv fMap
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling
    (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < Fin.last 3)
    (horn₃₂.desc f₀ f₁ f₃ h₀₂ h₁₂ h₂₃)
  have hτ1 : stdSimplex.δ (1 : Fin 4) ≫ τ = f₁ := by
    have h := congrArg (horn₃₂.ι₁ ≫ ·) hτ
    rw [horn₃₂.ι₁_desc, ← Category.assoc, SSet.horn.ι_ι] at h; exact h.symm
  have hτ3 : stdSimplex.δ (3 : Fin 4) ≫ τ = f₃ := by
    have h := congrArg (horn₃₂.ι₃ ≫ ·) hτ
    rw [horn₃₂.ι₃_desc, ← Category.assoc, SSet.horn.ι_ι] at h; exact h.symm
  -- Monotone map `mRetA : Δ[1] ⊗ Δ[2] ⟶ Δ[3]` sending `(0, j) ↦ j` and `(1, j) ↦ 3`.
  let mRetA : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ Δ[3] :=
    { app := fun ⟨n⟩ ↦ TypeCat.ofHom fun p ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦
          if stdSimplex.asOrderHom p.1 i = 0 then (stdSimplex.asOrderHom p.2 i).castSucc else 3,
          fun _ _ hij ↦ fin23_to_fin4_retA_mono ((stdSimplex.asOrderHom p.1).monotone hij)
            ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
      naturality := fun _ _ _ ↦ by ext ⟨p1, p2⟩; apply stdSimplex.ext; intro i; rfl }
  let H₀ := mRetA ≫ τ
  let H₁ := fst (Δ[1] : SSet.{u + 1}) Δ[2] ≫ gMap
  have hAgree : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ H₀ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ H₁ := by
    have h1A : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ mRetA =
        SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) := by
      ext ⟨n⟩ e; apply stdSimplex.ext; intro i
      show (if (1 : Fin 2) = 0 then (stdSimplex.asOrderHom e i).castSucc else 3) = 3; simp
    have h3Z : (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) ≫ τ =
        SSet.const Z := by
      have h30 : SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h30, Category.assoc, Category.assoc, hτ1]
      dsimp only [f₁]
      rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)),
        show (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl,
        Category.id_comp]
      apply SSet.yonedaEquiv.injective; rw [hfTgt, SSet.yonedaEquiv_const]
    have hL : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ H₀ =
        SSet.const Z := by
      dsimp only [H₀]
      rw [← Category.assoc, h1A, SSet.const_comp]
      have h3v : τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 3) = Z := by
        have h := congrArg SSet.yonedaEquiv h3Z
        rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
      rw [h3v]
    have hR : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[2] : SSet.{u + 1})) ≫ H₁ =
        SSet.const Z := by
      dsimp only [H₁]
      rw [← Category.assoc, lift_fst, SSet.const_comp]
      have hgv : gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = Z := by
        rw [← hgTgt, stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
      rw [hgv]
    rw [hL, hR]
  let H : (Λ[2, 2] : SSet.{u + 1}) ⊗ Δ[2] ⟶ X := horn22ProdGlue H₀ H₁ hAgree
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Λ[2, 2] : SSet.{u + 1})).obj X := curry H
  let mRetA1 : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[2] :=
    { app := fun ⟨n⟩ ↦ TypeCat.ofHom fun p ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun i ↦
          if stdSimplex.asOrderHom p.1 i = 0 then
            if stdSimplex.asOrderHom p.2 i = 0 then 0 else 1
          else 2,
          fun _ _ hij ↦ fin22_to_fin3_retA1_mono ((stdSimplex.asOrderHom p.1).monotone hij)
            ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
      naturality := fun _ _ _ ↦ by ext ⟨p1, p2⟩; apply stdSimplex.ext; intro i; rfl }
  have hmA1 : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ mRetA =
      mRetA1 ≫ stdSimplex.δ (1 : Fin 4) := by
    ext ⟨n⟩ ⟨p1, p2⟩; apply stdSimplex.ext; intro i
    show (if stdSimplex.asOrderHom p1 i = 0 then
        (Fin.succAbove (1 : Fin 3) (stdSimplex.asOrderHom p2 i)).castSucc else 3) =
      Fin.succAbove (1 : Fin 4) (if stdSimplex.asOrderHom p1 i = 0 then
        if stdSimplex.asOrderHom p2 i = 0 then 0 else 1 else 2)
    generalize hv1 : stdSimplex.asOrderHom p1 i = v1
    generalize hv2 : stdSimplex.asOrderHom p2 i = v2
    fin_cases v1 <;> fin_cases v2 <;> decide
  have hmA1σ : mRetA1 ≫ stdSimplex.σ (0 : Fin 2) = fst (Δ[1] : SSet.{u + 1}) Δ[1] := by
    ext ⟨n⟩ ⟨p1, p2⟩; apply stdSimplex.ext; intro i
    show Fin.predAbove (0 : Fin 2) (if stdSimplex.asOrderHom p1 i = 0 then
        if stdSimplex.asOrderHom p2 i = 0 then 0 else 1 else 2) = stdSimplex.asOrderHom p1 i
    generalize hv1 : stdSimplex.asOrderHom p1 i = v1
    generalize hv2 : stdSimplex.asOrderHom p2 i = v2
    fin_cases v1 <;> fin_cases v2 <;> decide
  have hδ1σ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      SSet.const (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hRhs : uncurry (SSet.const (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d) :
        (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Λ[2, 2] : SSet.{u + 1})).obj X) =
        fst (Λ[2, 2] : SSet.{u + 1}) Δ[1] ≫ d := uncurry_functionSpaceDiagramPoint d Δ[1]
    rw [hRhs]
    have hExch (k : Fin 3) (hk : k ≠ 2) :
        (horn.ι 2 k hk ▷ (Δ[1] : SSet.{u + 1})) ≫ ((Λ[2, 2] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) =
        ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ (horn.ι 2 k hk ▷ (Δ[2] : SSet.{u + 1})) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    have hMap1 : (horn.ι 2 (1 : Fin 3) (by decide) ▷ Δ[1]) ≫
        (((Λ[2, 2] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ H) =
        fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ (horn.ι 2 (1 : Fin 3) (by decide) ≫ d) := by
      rw [← Category.assoc, hExch 1 (by decide), Category.assoc, horn22ProdGlue_ι₁]
      dsimp only [H₀]
      rw [← Category.assoc, hmA1, Category.assoc, hτ1]
      dsimp only [f₁]
      rw [← Category.assoc, hmA1σ]
    have hMap0 : (horn.ι 2 (0 : Fin 3) (by decide) ▷ Δ[1]) ≫
        (((Λ[2, 2] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ H) =
        fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ (horn.ι 2 (0 : Fin 3) (by decide) ≫ d) := by
      rw [← Category.assoc, hExch 0 (by decide), Category.assoc, horn22ProdGlue_ι₀]
      dsimp only [H₁]
      rw [← Category.assoc, whiskerLeft_fst]
    ext ⟨n⟩ ⟨u, t⟩
    rcases horn22_simplex_avoids u with hAv1 | hAv0
    · let e : (Δ[1] : SSet.{u + 1}) _⦋n.len⦌ :=
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ if stdSimplex.asOrderHom u.val i = 0 then 0 else 1, fun _ _ hij ↦
            fin3_to_fin2_0_mono ((stdSimplex.asOrderHom u.val).monotone hij)⟩)
      have he : (horn.ι 2 (1 : Fin 3) (by decide)).app (op n) e = u := by
        apply Subtype.ext; apply stdSimplex.ext; intro i
        have hne := hAv1 i
        show Fin.succAbove (1 : Fin 3) (if stdSimplex.asOrderHom u.val i = 0 then 0 else 1) =
          stdSimplex.asOrderHom u.val i
        generalize hv : stdSimplex.asOrderHom u.val i = v at hne ⊢
        fin_cases v
        · rfl
        · exact absurd rfl hne
        · rfl
      rw [← he]
      exact congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X ↦ m.app (op n) (e, t)) hMap1
    · let e : (Δ[1] : SSet.{u + 1}) _⦋n.len⦌ :=
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ if stdSimplex.asOrderHom u.val i = 2 then 1 else 0, fun _ _ hij ↦
            fin3_to_fin2_1_mono ((stdSimplex.asOrderHom u.val).monotone hij)⟩)
      have he : (horn.ι 2 (0 : Fin 3) (by decide)).app (op n) e = u := by
        apply Subtype.ext; apply stdSimplex.ext; intro i
        have hne := hAv0 i
        show Fin.succAbove (0 : Fin 3) (if stdSimplex.asOrderHom u.val i = 2 then 1 else 0) =
          stdSimplex.asOrderHom u.val i
        generalize hv : stdSimplex.asOrderHom u.val i = v at hne ⊢
        fin_cases v
        · exact absurd rfl hne
        · rfl
        · rfl
      rw [← he]
      exact congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X ↦ m.app (op n) (e, t)) hMap0
  let d' : (Λ[2, 2] : SSet.{u + 1}) ⟶ X :=
    (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X).symm
      (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  have hd'Eq : d' = lift (𝟙 (Λ[2, 2] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ≫ H := by
    apply (functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have hL : uncurry (SSet.yonedaEquiv.symm (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 3)))) =
        ((Λ[2, 2] : SSet.{u + 1}) ◁ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) ≫ H := by
      rw [← uncurry_curry H, ← uncurry_natural_left]
      exact congrArg uncurry
        ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) σ).symm)
    rw [hL, SSet.yonedaEquiv_symm_zero, uncurry_const_functionSpaceVertex]
    ext ⟨n⟩ ⟨u, z⟩
    change H.app (op n) (u, (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))).app (op n) z) =
      H.app (op n) (u, (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))).app (op n) u)
    congr 1
  obtain ⟨q', hq'Base, hq'Lim⟩ := FilteredToposCartesianSections.IsInfinityTopos.exists_limitDiagram_small hX d'
  let sq' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X := horn22LeftConeIsoSquare.inv ≫ q'
  have hsq' : IsPullbackSquare sq' := by
    rw [IsPullbackSquare, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]; exact hq'Lim
  have hcospan' : cospanOfSquare sq' = d' := by
    dsimp only [cospanOfSquare, sq']
    rw [← Category.assoc _ horn22LeftConeIsoSquare.inv, Iso.hom_inv_id, Category.id_comp]
    exact hq'Base
  have hCorner (k : Fin 3) :
      sq'.app (op ⦋0⦌) ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm k, mem_horn22_vertex k⟩) =
      d'.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, mem_horn22_vertex k⟩ :=
    congrArg (fun m : (Λ[2, 2] : SSet.{u + 1}) ⟶ X ↦
      m.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, mem_horn22_vertex k⟩) hcospan'
  have hsq'10 : sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) = A' := by
    rw [← horn22LeftConeIsoSquare_hom_vertex0, hCorner 0, hd'Eq]
    have hv : (⟨stdSimplex.obj₀Equiv.symm 0, mem_horn22_vertex 0⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) =
        (horn.ι 2 (1 : Fin 3) (by decide)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    change H.app (op ⦋0⦌) (⟨stdSimplex.obj₀Equiv.symm 0, _⟩, stdSimplex.obj₀Equiv.symm 1) = A'
    rw [hv]
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ X ↦
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))
      (horn22ProdGlue_ι₁ H₀ H₁ hAgree)
    change H.app (op ⦋0⦌) ((horn.ι 2 1 _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
      stdSimplex.obj₀Equiv.symm 1) = τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) at h1
    rw [h1]
    have h10 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 4)) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h2 := congrArg (fun m : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv m)
      (calc (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) ≫ τ
          = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ τ := by
              rw [h10, Category.assoc, Category.assoc]
        _ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σA.simplex := by
              rw [hτ3]
        _ = SSet.yonedaEquiv.symm A' := by
              rw [stdSimplex.δ_comp_yonedaEquiv_symm, σA.d₂, stdSimplex.δ_comp_yonedaEquiv_symm,
                iEdge.tgt_eq]; rfl)
    rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h2
    exact h2
  have hsq'01 : sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) = B := by
    rw [← horn22LeftConeIsoSquare_hom_vertex1, hCorner 1, hd'Eq]
    have hv : (⟨stdSimplex.obj₀Equiv.symm 1, mem_horn22_vertex 1⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) =
        (horn.ι 2 (0 : Fin 3) (by decide)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    change H.app (op ⦋0⦌) (⟨stdSimplex.obj₀Equiv.symm 1, _⟩, stdSimplex.obj₀Equiv.symm 1) = B
    rw [hv]
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ X ↦
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))
      (horn22ProdGlue_ι₀ H₀ H₁ hAgree)
    change H.app (op ⦋0⦌) ((horn.ι 2 0 _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
      stdSimplex.obj₀Equiv.symm 1) = gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) at h1
    rw [h1, ← hgSrc, stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  have hsq'11 : sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) = Z := by
    rw [← horn22LeftConeIsoSquare_hom_vertex2, hCorner 2, hd'Eq]
    have hv : (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) =
        (horn.ι 2 (0 : Fin 3) (by decide)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
    change H.app (op ⦋0⦌) (⟨stdSimplex.obj₀Equiv.symm 2, _⟩, stdSimplex.obj₀Equiv.symm 1) = Z
    rw [hv]
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ X ↦
      m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1))
      (horn22ProdGlue_ι₀ H₀ H₁ hAgree)
    change H.app (op ⦋0⦌) ((horn.ι 2 0 _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1),
      stdSimplex.obj₀Equiv.symm 1) = gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) at h1
    rw [h1, ← hgTgt, stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  let v₀ := functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d
  let v₁ := functionSpaceVertexEquiv (Λ[2, 2] : SSet.{u + 1}) X d'
  have hv₁ : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁ :=
    (Equiv.apply_symm_apply _ _).symm
  have hv₀ : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀ := by
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Λ[2, 2] : SSet.{u + 1})).obj X ↦
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m)) hδ1σ
    rw [SSet.comp_const, SSet.yonedaEquiv_const, ← Category.assoc] at h1
    have h01 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (1 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [h01, SSet.const_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  have hv₂ : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) = v₀ := by
    have h1 := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Λ[2, 2] : SSet.{u + 1})).obj X ↦
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)) hδ1σ
    rw [SSet.comp_const, SSet.yonedaEquiv_const, ← Category.assoc] at h1
    have h02 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (1 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [h02, SSet.const_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  let e01 : Edge v₀ v₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          stdSimplex.δ (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const, hv₀])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          stdSimplex.δ (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const, hv₁])
  let e12 : Edge v₁ v₀ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          stdSimplex.δ (0 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const, hv₁])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
          stdSimplex.δ (0 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const, hv₂])
  let hComp : Edge.CompStruct e01 e12 (Edge.id v₀) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hδ1σ, yonedaEquiv_const_one])
  let hRetCospan : Retract (diagramHomotopyObject (cospanOfSquare sq))
      (diagramHomotopyObject (cospanOfSquare sq')) := by
    rw [hcospan']
    exact ⟨HomotopyCategory.homMk e01, HomotopyCategory.homMk e12,
      (HomotopyCategory.homMk_comp_homMk hComp).trans (HomotopyCategory.homMk_id v₀)⟩
  exact ⟨sq', hsq', hsq'10, hsq'01, hsq'11,
    nonempty_retract_pullback_of_cospan_retract hX hsq hsq' hRetCospan⟩

/-- **Universal colimit reduction for pullbacks in the left corner `A`.**
If `sq` is a pullback square in an ∞-topos `X` and `qA : K▷ ⟶ X` is a `τ`-small colimit cone with
apex `sq(1, 0)` such that every pullback of `qA(k)` with `sq(0, 1)` over `sq(1, 1)` is `τ`-compact,
then `sq(0, 0)` is `τ`-compact. -/
private theorem isKappaCompactObject_pullback_of_colimit_left
    {X K : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular) (hK : HasCardinalLT K.N τ)
    (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) (hsq : IsPullbackSquare sq)
    (qA : simplicialRightCone K ⟶ X) (hqA : IsColimitDiagram qA)
    (hqAApex : simplicialRightConePoint.app K ≫ qA =
      SSet.const (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)))
    (hVert : ∀ (k : K _⦋0⦌) (sqk : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X),
      IsPullbackSquare sqk →
      sqk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
        (simplicialRightConeDiagram.app K ≫ qA).app (op ⦋0⦌) k →
      sqk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) →
      sqk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) →
      IsKappaCompactObject.{u + 1, u, u} τ
        (sqk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))) :
    IsKappaCompactObject.{u + 1, u, u} τ
      (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
  let e_sq : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := curry sq
  let f : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    stdSimplex.δ (1 : Fin 2) ≫ e_sq
  have hf1 : f ≫ arrowEndpoint X 1 = simplicialJoinInr K Δ[0] ≫ qA := by
    change stdSimplex.δ (1 : Fin 2) ≫ curry sq ≫ arrowEndpoint X 1 =
      simplicialRightConePoint.app K ≫ qA
    rw [hqAApex]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hEnd := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⟶ X ↦
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m))
      (curry_arrowEndpoint (1 : Fin 2) sq)
    rw [← Category.assoc] at hEnd ⊢
    rw [hEnd]
    change SSet.yonedaEquiv
      (stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint (1 : Fin 2) (Δ[1] : SSet.{u + 1}) ≫ sq) = _
    rw [← Category.assoc]
    have hpt : stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint (1 : Fin 2) (Δ[1] : SSet.{u + 1}) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i; rfl)
    rw [hpt, SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨β, hβCart, hβ1, hβApex, hβ0Col⟩ := hX.exists_isColimitDiagram_pullback (K := K) hqA f hf1
  have hXτ : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ :=
    ⟨inferInstance, hτ, fun _ d ↦ IsInfinityTopos.admitsSmallColimits.{u, u + 1} hX d⟩
  have hApex0 : colimitConeApex (β ≫ arrowEndpoint X 0) =
      sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [colimitConeApex]
    rw [← Category.assoc, hβApex]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry sq ≫ arrowEndpoint X 0) = _
    rw [curry_arrowEndpoint]
    have hpt : stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint (0 : Fin 2) (Δ[1] : SSet.{u + 1}) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i; rfl)
    rw [← Category.assoc, hpt, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← hApex0]
  refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hXτ hK (β ≫ arrowEndpoint X 0)
    hβ0Col fun k ↦ ?_
  let leg_k : (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k)
  let e_k : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := leg_k ≫ β
  have hsq_k : IsPullbackSquare (uncurry e_k) := by
    have hLim : IsLimitDiagram (arrowCoherentSquare e_k) := hβCart leg_k
    rwa [arrowCoherentSquare_eq_horn22LeftConeIsoSquare] at hLim
  -- Compose `e_k` and `e_sq` in `Fun(Δ[1], X)` (their common vertex is `f`).
  have hTgt_ek : stdSimplex.δ (0 : Fin 2) ≫ e_k = f := by
    dsimp only [e_k, leg_k]
    rw [← Category.assoc, ← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialRightConePoint.app Δ[0] := by
      apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
    rw [h0, simplicialRightConePoint_comp_map]
    exact hβApex
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory Δ[1] X
  let e1 : Edge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e_k)) (SSet.yonedaEquiv f) :=
    Edge.mk (SSet.yonedaEquiv e_k)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hTgt_ek])
  let e2 : Edge (SSet.yonedaEquiv f) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e_sq)) :=
    Edge.mk (SSet.yonedaEquiv e_sq)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp])
  obtain ⟨eComp, heComp⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk e1 ≫ HomotopyCategory.homMk e2)
  obtain ⟨T⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq heComp.symm
  let Tmap : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    SSet.yonedaEquiv.symm T.simplex
  -- Swap `uncurry Tmap : Δ[1] ⊗ Δ[2] ⟶ X` to a pasting prism `σ : Δ[2] ⊗ Δ[1] ⟶ X`.
  let σ : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
    (β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry Tmap
  have hFace (i : Fin 3) :
      (stdSimplex.δ i ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ σ =
        (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry (stdSimplex.δ i ≫ Tmap) := by
    dsimp only [σ]
    have hB : (stdSimplex.δ i ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫
        (β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
        (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
        ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ i) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [← Category.assoc, hB, Category.assoc, ← uncurry_natural_left]
  have hT2 : stdSimplex.δ (2 : Fin 3) ≫ Tmap = e_k := by
    dsimp only [Tmap]; rw [stdSimplex.δ_comp_yonedaEquiv_symm, T.d₂]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv e_k
  have hT0 : stdSimplex.δ (0 : Fin 3) ≫ Tmap = e_sq := by
    dsimp only [Tmap]; rw [stdSimplex.δ_comp_yonedaEquiv_symm, T.d₀]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv e_sq
  have hLeft : IsPullbackSquare (leftSquareInclusion ≫ σ) := by
    dsimp only [leftSquareInclusion]
    rw [hFace 2, hT2]
    exact (isPullbackSquare_swap (uncurry e_k)).2 hsq_k
  have hRight : IsPullbackSquare (rightSquareInclusion ≫ σ) := by
    dsimp only [rightSquareInclusion]
    rw [hFace 0, hT0, uncurry_curry]
    exact (isPullbackSquare_swap sq).2 hsq
  have hOuterSwap : IsPullbackSquare (outerSquareInclusion ≫ σ) :=
    (isPullbackSquare_left_iff_outer_of_right σ hRight).1 hLeft
  let sqk : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X := uncurry (stdSimplex.δ (1 : Fin 3) ≫ Tmap)
  have hsqk : IsPullbackSquare sqk := by
    dsimp only [outerSquareInclusion] at hOuterSwap
    rw [hFace 1] at hOuterSwap
    exact (isPullbackSquare_swap sqk).1 hOuterSwap
  -- Evaluate the 4 corners of `sqk = uncurry (δ₁ ≫ Tmap)`.
  have hEval (a b : Fin 2) :
      sqk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) =
      (stdSimplex.δ (1 : Fin 3) ≫ Tmap ≫ arrowEndpoint X a).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm b) := by
    have h1 := curry_arrowEndpoint a sqk
    rw [curry_uncurry] at h1
    rw [← Category.assoc, h1]
    rfl
  have hδ1Src : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      stdSimplex.δ (1 : Fin 3) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hδ1Tgt : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      stdSimplex.δ (1 : Fin 3) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hCorner0 (a : Fin 2) :
      sqk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm 0) =
      (simplicialRightConeDiagram.app K ≫ β ≫ arrowEndpoint X a).app (op ⦋0⦌) k := by
    rw [hEval a 0]
    have h1 := congrArg SSet.yonedaEquiv
      (calc stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ Tmap ≫ arrowEndpoint X a
          = (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫ Tmap ≫ arrowEndpoint X a := by
              rw [← Category.assoc, hδ1Src]
        _ = stdSimplex.δ (1 : Fin 2) ≫ e_k ≫ arrowEndpoint X a := by
              rw [Category.assoc, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), hT2]
        _ = SSet.const k ≫ simplicialRightConeDiagram.app K ≫ β ≫ arrowEndpoint X a := by
              dsimp only [e_k, leg_k]
              have h1' : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
                  simplicialRightConeDiagram.app Δ[0] := by
                apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
              rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h1',
                ← simplicialRightConeDiagram.naturality, Category.assoc, Category.assoc]; rfl)
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.const_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  have hCorner1 (a : Fin 2) :
      sqk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm 1) =
      sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm 1) := by
    rw [hEval a 1]
    have h1 := congrArg SSet.yonedaEquiv
      (calc stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ Tmap ≫ arrowEndpoint X a
          = (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ Tmap ≫ arrowEndpoint X a := by
              rw [← Category.assoc, hδ1Tgt]
        _ = stdSimplex.δ (0 : Fin 2) ≫ e_sq ≫ arrowEndpoint X a := by
              rw [Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), hT0]
        _ = stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint a (Δ[1] : SSet.{u + 1}) ≫ sq := by
              rw [curry_arrowEndpoint]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm 1) ≫ sq := by
              rw [← Category.assoc]
              congr 1
              apply SSet.yonedaEquiv.injective
              apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i; rfl))
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.const_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  rw [← hCorner0 0]
  refine hVert k sqk hsqk ?_ (hCorner1 0) (hCorner1 1)
  rw [hCorner0 1, hβ1]

/-- Every `τ`-compact object `Z` of an ∞-topos `X` presented as a localization `L : 𝒫(C) ⇄ X : R`
(with `R` `κ_cont`-continuous and `τ ≥ κ_cont` regular) is a retract of `L(F)` where `F` is the
apex of a `τ`-small colimit cone of representables in `𝒫(C)`. -/
private theorem exists_retract_L_smallRepresentableColimit
    {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
    {L : printedPresheaves C ⟶ X} {R : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (Z : X _⦋0⦌) (hZ : IsKappaCompactObject.{u + 1, u, u} τ Z) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (_ : HasCardinalLT K.N τ)
      (qP : simplicialRightCone K ⟶ printedPresheaves C),
      IsColimitDiagram qP ∧
      (∀ k : K _⦋0⦌, ∃ c : C _⦋0⦌,
        (simplicialRightConeDiagram.app K ≫ qP).app (op ⦋0⦌) k = printedYonedaVertex c) ∧
      Nonempty (Retract (HomotopyCategory.mk Z)
        (HomotopyCategory.mk (L.app (op ⦋0⦌) (colimitConeApex qP)))) := by
  let P := printedPresheaves C
  let K_all := printedYonedaDensityIndex C (R.app (op ⦋0⦌) Z)
  let : FunctorToTypes.Small.{u} K_all := printedYonedaDensityIndex_degreewiseSmall C (R.app (op ⦋0⦌) Z)
  let F_sub := smallSimplicialSubsetDiagram K_all τ
  obtain ⟨Q, hQ, hStage, hCol⟩ := exists_printedYonedaDensityStageColimit C (R.app (op ⦋0⦌) Z) hτ
  let J := nerve (SmallSimplicialSubsets K_all τ)
  let : FunctorToTypes.Small.{u} J := small_nerve_smallSimplicialSubsets K_all τ
  have hJFilt : IsKappaFiltered J τ := isKappaFiltered_smallSimplicialSubsets K_all hτ
  let cP : simplicialRightCone J ⟶ P :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F_sub) ≫ Q
  have hcPApex : simplicialRightConePoint.app J ≫ cP = SSet.const (R.app (op ⦋0⦌) Z) := by
    have h1 := congrArg (simplicialRightConePoint.app K_all ≫ ·) hQ
    rw [← Category.assoc, simplicialRightConePoint_comp_map, printedYonedaDensityCone_apex] at h1
    dsimp only [cP]
    rw [← Category.assoc, simplicialRightConePoint_comp_map, h1]
  -- Postcompose `cP` with `L` (left adjoint preserves all small colimits!).
  have hcLCol : IsColimitDiagram (cP ≫ L) := hAdj.isColimitDiagram_comp cP hCol
  -- Obtain the counit isomorphism `L (R Z) ≅ Z` from `L ⊣ R` and `R` fully faithful.
  obtain ⟨H⟩ := nonempty_homotopyAdjunction hAdj
  obtain ⟨hRff⟩ := hR.ordinary
  have hCounitIso : IsIso (H.counit.app (HomotopyCategory.mk Z)) := by
    let t := hRff.preimage (H.unit.app ((mapHomotopyCategory R).obj (HomotopyCategory.mk Z)))
    have ht1 : t ≫ H.counit.app (HomotopyCategory.mk Z) = 𝟙 _ := hRff.map_injective (by
      rw [(mapHomotopyCategory R).map_comp, hRff.map_preimage, (mapHomotopyCategory R).map_id]
      exact H.right_triangle_components _)
    have ht2 : H.counit.app (HomotopyCategory.mk Z) ≫ t = 𝟙 _ := by
      apply (H.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, (mapHomotopyCategory R).map_comp,
        ← Category.assoc, H.right_triangle_components, Category.id_comp]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      rw [(mapHomotopyCategory R).map_id, Category.comp_id]
      exact hRff.map_preimage _
    exact ⟨⟨t, ht2, ht1⟩⟩
  let eLRZ : HomotopyCategory.mk (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) Z)) ≅ HomotopyCategory.mk Z :=
    asIso (H.counit.app (HomotopyCategory.mk Z))
  have hLRZ_comp : IsKappaCompactObject.{u + 1, u, u} τ (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) Z)) :=
    hZ.of_iso eLRZ.symm
  have hcLApex : simplicialRightConePoint.app J ≫ (cP ≫ L) =
      SSet.const (L.app (op ⦋0⦌) (R.app (op ⦋0⦌) Z)) := by
    rw [← Category.assoc, hcPApex, SSet.const_comp]
  obtain ⟨a, ⟨hRet⟩⟩ := hLRZ_comp.exists_retract_filteredConeVertex hJFilt (cP ≫ L) hcLCol hcLApex
  let S : SmallSimplicialSubsets K_all τ := nerveEquiv a
  let qP : simplicialRightCone S.val.toSSet ⟶ P :=
    DiagramDecomposition.coneMap F_sub S ≫ simplicialRightConeDiagram.app _ ≫ Q
  have hqPCol : IsColimitDiagram qP := hStage S
  have hSSmall : FunctorToTypes.Small.{u} S.val.toSSet := fun d ↦
    small_of_injective (f := fun x : S.val.toSSet.obj d ↦ (x.val : K_all.obj d)) Subtype.val_injective
  have hSCard : HasCardinalLT S.val.toSSet.N τ := S.property
  have hStageBase : simplicialRightConeDiagram.app S.val.toSSet ≫ qP =
      S.val.ι ≫ printedYonedaDensityDiagram C (R.app (op ⦋0⦌) Z) := by
    have hbase := congrArg (simplicialRightConeDiagram.app K_all ≫ ·) hQ
    change simplicialRightConeDiagram.app K_all ≫
        simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F_sub) ≫ Q = _ at hbase
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
      printedYonedaDensityCone_diagram] at hbase
    simp only [Functor.id_obj, Functor.id_map] at hbase
    change simplicialRightConeDiagram.app (F_sub.obj S).left ≫
      DiagramDecomposition.coneMap F_sub S ≫
      simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F_sub) ≫ Q = _
    rw [← Category.assoc, ← Category.assoc,
      DiagramDecomposition.simplicialRightConeDiagram_coneMap, Category.assoc, Category.assoc, hbase]
    rfl
  have hStageApex : (simplicialRightConeDiagram.app J ≫ cP).app (op ⦋0⦌) a = colimitConeApex qP := by
    have ha : nerveEquiv.symm S = a := Equiv.symm_apply_apply _ _
    have hnat := (simplicialRightConeDiagram.naturality (DiagramDecomposition.nerveInclusion F_sub)).symm
    have hu : simplicialRightConeDiagram.app J ≫ cP =
        DiagramDecomposition.nerveInclusion F_sub ≫ simplicialRightConeDiagram.app _ ≫ Q := by
      dsimp only [cP]
      exact (Category.assoc ..).symm.trans ((congrArg (· ≫ Q) hnat).trans (Category.assoc ..))
    rw [← ha, hu]
    change (simplicialRightConeDiagram.app _ ≫ Q).app (op ⦋0⦌) (DiagramDecomposition.vertex F_sub S) =
      SSet.yonedaEquiv (simplicialRightConePoint.app S.val.toSSet ≫ DiagramDecomposition.coneMap F_sub S ≫
        simplicialRightConeDiagram.app _ ≫ Q)
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change (simplicialRightConeDiagram.app _ ≫ Q).app (op ⦋0⦌) (DiagramDecomposition.vertex F_sub S) =
      (simplicialRightConeDiagram.app _ ≫ Q).app (op ⦋0⦌)
        ((DiagramDecomposition.coneMap F_sub S).app (op ⦋0⦌) (simplicialRightConeVertex _))
    rw [DiagramDecomposition.coneMap_vertex]
  have hStageApexL : (simplicialRightConeDiagram.app J ≫ (cP ≫ L)).app (op ⦋0⦌) a =
      L.app (op ⦋0⦌) (colimitConeApex qP) := by
    rw [← Category.assoc]
    change L.app (op ⦋0⦌) ((simplicialRightConeDiagram.app J ≫ cP).app (op ⦋0⦌) a) = _
    rw [hStageApex]
  refine ⟨S.val.toSSet, hSSmall, hSCard, qP, hqPCol, fun k ↦ ?_, ?_⟩
  · rw [hStageBase]
    let x := (S.val.ι ≫ PointwiseKanExtension.linkProjection (printedYonedaEmbedding C)
      (SSet.const (R.app (op ⦋0⦌) Z))).app (op ⦋0⦌) k
    refine ⟨x.down, ?_⟩
    rfl
  · refine ⟨⟨eLRZ.inv ≫ hRet.i ≫ eqToHom (congrArg HomotopyCategory.mk hStageApexL),
      eqToHom (congrArg HomotopyCategory.mk hStageApexL.symm) ≫ hRet.r ≫ eLRZ.hom, by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc hRet.i, hRet.retract, Category.id_comp, Iso.inv_hom_id]⟩⟩

end ToposCompactPullbackClosure

open ToposCompactPullbackClosure in
set_option maxHeartbeats 800000 in
/-- **Pullback closure of `τ`-compact objects in an ∞-topos at all sufficiently large regular
ranks (no sharpness hypothesis).**

For every ∞-topos `X : SSet.{u + 1}`, there exists a cardinal threshold `κ₀ : Cardinal.{u}` such
that for **every** regular cardinal `τ ≥ κ₀`, the full subcategory of `τ`-compact objects of `X`
is closed under pullbacks. -/
theorem IsInfinityTopos.exists_pullbackClosedCompactObjects_threshold
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ κ₀ : Cardinal.{u}, ∀ {τ : Cardinal.{u}}, τ.IsRegular → κ₀ ≤ τ →
      ∀ sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare sq →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
  -- Step 1: Present `X` as an accessible left exact localization `L : 𝒫(C) ⇄ X : R`.
  obtain ⟨C, hC, L, R, hAdj, hR, hL, κ_cont, hRκ⟩ :=
    FilteredToposCartesianSections.exists_printedPresheaf_presentation hX
  let P := printedPresheaves C
  have hPPres : IsPresentableQuasicategory.{u, u + 1} P :=
    PresheafPresentabilityUniversal.isPresentableQuasicategory_printedPresheaves C
  have hPAcc0 : IsKappaAccessibleQuasicategory.{u + 1, u, u} P Cardinal.aleph0.{u} :=
    PresheafPresentabilityUniversal.isKappaAccessibleQuasicategory_printedPresheaves C
      Cardinal.isRegular_aleph0
  have hPCol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P := hPPres.2
  have hLRκ : IsKappaContinuousOfSize (L ≫ R) κ_cont := by
    refine ⟨inferInstance, inferInstance, hRκ.isRegular,
      fun _ d ↦ hPCol d, fun hK c hc ↦ ?_⟩
    exact Category.assoc c L R ▸ hRκ.preserves_colimit hK (c ≫ L) (hAdj.isColimitDiagram_comp c hc)
  -- Step 2: Obtain a `u`-small localizing set `S₀` with `IsLocal S₀ z ↔ z ∈ essImage R`.
  obtain ⟨S₀, -, hS₀Small, hS₀Loc⟩ :=
    (hAdj.exists_isKappaContinuousOfSize_comp_iff hR hPPres.1).1 ⟨κ_cont, hLRκ⟩
  -- Step 3: Bound the compactness ranks of all endpoints of `S₀`, construct their codiagonals,
  -- and choose a single regular cardinal `μ` above `κ_cont`, `κ_P`, and all codiagonal endpoints.
  obtain ⟨κ_P, hκP⟩ := exists_pullbackClosedCompactObjects_printedPresheaves C
  let : Small.{u} S₀ := hS₀Small
  have hEndRank (f : S₀) (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
      ∃ κ : Cardinal.{u}, Cardinal.aleph0.{u} ≤ κ ∧ κ.IsRegular ∧
        IsKappaCompactObject.{u + 1, u, u} κ (f.val.app (op ⦋0⦌) i) :=
    exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory hPAcc0 (f.val.app (op ⦋0⦌) i)
  choose κEnd hκEnd_le hκEnd_reg hκEnd_comp using hEndRank
  let κ₁ : Cardinal.{u} := Order.succ (max Cardinal.aleph0.{u}
    (⨆ p : Shrink.{u} S₀ × Fin 2,
      κEnd ((equivShrink S₀).symm p.1) (stdSimplex.obj₀Equiv.symm p.2)))
  have hκ₁_reg : κ₁.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hS₀_comp (f : (Δ[1] : SSet.{u + 1}) ⟶ P) (hf : f ∈ S₀) (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} κ₁ (f.app (op ⦋0⦌) i) := by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    have hle : κEnd ⟨f, hf⟩ (stdSimplex.obj₀Equiv.symm j) ≤ κ₁ := by
      refine le_trans ?_ (Order.le_succ _)
      refine le_trans ?_ (le_max_right _ _)
      have hsup := le_ciSup (f := fun p : Shrink.{u} S₀ × Fin 2 ↦
        κEnd ((equivShrink S₀).symm p.1) (stdSimplex.obj₀Equiv.symm p.2))
        Cardinal.bddAbove_of_small (equivShrink S₀ ⟨f, hf⟩, j)
      simpa [Equiv.symm_apply_apply] using hsup
    exact (hκEnd_comp ⟨f, hf⟩ (stdSimplex.obj₀Equiv.symm j)).of_le hκ₁_reg hle
  -- Construct codiagonals in `stronglySaturatedClosure S₀` for every `f ∈ S₀`.
  let S := stronglySaturatedClosure.{u + 1, u} S₀
  have hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S :=
    (isLeast_stronglySaturatedClosure.{u + 1, u} S₀).1.1
  have hSSat : IsSaturated.{u + 1, u} S :=
    hS.isSaturated (hasInitialObject_of_admitsSmallColimits hPCol)
  have hPκ₁Lift : HasSmallKappaFilteredColimits.{u + 1, u + 1, u} P (Cardinal.lift.{u + 1} κ₁) :=
    ⟨inferInstance, Cardinal.isRegular_lift_iff.2 hκ₁_reg, fun _ d ↦ hPCol d⟩
  have hCodRaw (f : S₀) :
      ∃ (a b : ℕ → P _⦋0⦌) (t : ∀ n, Edge (a n) (b n)),
        (∀ n, SSet.yonedaEquiv.symm (t n).edge ∈ S) ∧
        (∀ n, IsKappaCompactObject.{u + 1, u, u} κ₁ (a n)) ∧
        ∀ y, (∀ n (u : HomotopyCategory.mk (a n) ⟶ HomotopyCategory.mk y),
          ∃ v, HomotopyCategory.homMk (t n) ≫ v = u) →
            IsIso (LocalEquivalences.nativePrecomposition y f.val) := by
    obtain ⟨a, b, t, htS, haLift, hCrit⟩ := SaturatedCodiagonals.exists_codiagonals hSSat hPCol
      hPκ₁Lift f.val ((isLeast_stronglySaturatedClosure.{u + 1, u} S₀).1.2 f.property)
      (fun i ↦ (isKappaCompactObject_lift_iff.{u + 1, u, u, u + 1}).2 (hS₀_comp f.val f.property i))
    exact ⟨a, b, t, htS, fun n ↦ (isKappaCompactObject_lift_iff.{u + 1, u, u, u + 1}).1 (haLift n),
      hCrit⟩
  choose aCod bCod tCod htCodS haCodκ₁ hCodCrit using hCodRaw
  have hbRank (f : S₀) (n : ℕ) :
      ∃ κ : Cardinal.{u}, Cardinal.aleph0.{u} ≤ κ ∧ κ.IsRegular ∧
        IsKappaCompactObject.{u + 1, u, u} κ (bCod f n) :=
    exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory hPAcc0 (bCod f n)
  choose κB hκB_le hκB_reg hκB_comp using hbRank
  let μ : Cardinal.{u} := Order.succ
    (max (max κ_cont κ_P) (max κ₁
      (⨆ p : Shrink.{u} S₀ × ULift.{u} ℕ,
        κB ((equivShrink S₀).symm p.1) p.2.down)))
  have hμ_reg : μ.IsRegular := by
    refine Cardinal.isRegular_succ ?_
    exact le_trans hκ₁_reg.aleph0_le (le_trans (le_max_left _ _) (le_max_right _ _))
  have hκcont_μ : κ_cont ≤ μ :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (Order.le_succ _))
  have hκP_μ : κ_P ≤ μ :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (Order.le_succ _))
  have hκ₁_μ : κ₁ ≤ μ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (Order.le_succ _))
  have hCod_μ : ∀ f ∈ S₀, ∃ (a b : ℕ → P _⦋0⦌) (t : ∀ n, Edge (a n) (b n)),
      (∀ n, SSet.yonedaEquiv.symm (t n).edge ∈ S) ∧
      (∀ n, IsKappaCompactObject.{u + 1, u, u} μ (a n)) ∧
      (∀ n, IsKappaCompactObject.{u + 1, u, u} μ (b n)) ∧
      ∀ y, (∀ n (u : HomotopyCategory.mk (a n) ⟶ HomotopyCategory.mk y),
        ∃ v, HomotopyCategory.homMk (t n) ≫ v = u) →
          IsIso (LocalEquivalences.nativePrecomposition y f) := by
    intro f hf
    refine ⟨aCod ⟨f, hf⟩, bCod ⟨f, hf⟩, tCod ⟨f, hf⟩, htCodS ⟨f, hf⟩,
      fun n ↦ (haCodκ₁ ⟨f, hf⟩ n).of_le hμ_reg hκ₁_μ, fun n ↦ ?_, hCodCrit ⟨f, hf⟩⟩
    have hle : κB ⟨f, hf⟩ n ≤ μ := by
      refine le_trans ?_ (Order.le_succ _)
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_max_right _ _)
      have hsup := le_ciSup (f := fun p : Shrink.{u} S₀ × ULift.{u} ℕ ↦
        κB ((equivShrink S₀).symm p.1) p.2.down) Cardinal.bddAbove_of_small
        (equivShrink S₀ ⟨f, hf⟩, ULift.up n)
      simpa [Equiv.symm_apply_apply] using hsup
    exact (hκB_comp ⟨f, hf⟩ n).of_le hμ_reg hle
  -- Step 4: Return threshold `κ₀ := μ` and fix any regular cardinal `τ ≥ μ`.
  refine ⟨μ, fun {τ} hτ hμτ ↦ ?_⟩
  have hRτ : IsSmallKappaContinuous.{u + 1, u, u} R τ := by
    have hRSize : IsKappaContinuousOfSize R τ :=
      FilteredToposCartesianSections.isKappaContinuousOfSize_of_le hRκ hτ (hκcont_μ.trans hμτ)
    exact ⟨⟨inferInstance, hτ, fun hK d ↦ hRSize.exists_colimit hK d⟩,
      inferInstance,
      fun hK c hc ↦ hRSize.preserves_colimit hK c hc⟩
  have hL_pres_τ {Y : P _⦋0⦌} (hY : IsKappaCompactObject.{u + 1, u, u} τ Y) :
      IsKappaCompactObject.{u + 1, u, u} τ (L.app (op ⦋0⦌) Y) :=
    hAdj.isKappaCompactObject_image hRτ hY
  obtain ⟨H⟩ := nonempty_homotopyAdjunction hAdj
  obtain ⟨hRff⟩ := hR.ordinary
  -- Substep 4a: Pullback of `L(y(c₁)) ⟶ L(F) ⟵ L(y(c₂))` is `τ`-compact for `F ∈ P^τ`.
  have hRepRep : ∀ (c₁ c₂ : C _⦋0⦌) (F : P _⦋0⦌),
      IsKappaCompactObject.{u + 1, u, u} τ F →
      ∀ sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare sq →
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
          L.app (op ⦋0⦌) (printedYonedaVertex c₁) →
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
          L.app (op ⦋0⦌) (printedYonedaVertex c₂) →
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
          L.app (op ⦋0⦌) F →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
    intro c₁ c₂ F hF sq hsq h10 h01 h11
    -- Apply Claim 1 to approximate `F ⟶ E` as a `μ`-filtered colimit of `F_d ∈ P^τ`.
    obtain ⟨D₀, hD₀Small, hD₀Q, qP, E, eFE, hD₀Filt, hqPCol, hqPApex, heFESrc, heFETgt, heFES,
      hELoc, hD₀Vert⟩ := exists_filtered_local_approximation hPPres S₀ hμ_reg hτ hμτ hCod_μ F hF
    -- Extract the two edges of `cospanOfSquare sq`.
    let d := cospanOfSquare sq
    let fMap : (Δ[1] : SSet.{u + 1}) ⟶ X := horn.ι 2 (1 : Fin 3) (by decide) ≫ d
    let gMap : (Δ[1] : SSet.{u + 1}) ⟶ X := horn.ι 2 (0 : Fin 3) (by decide) ≫ d
    let hfEdge : Edge (L.app (op ⦋0⦌) (printedYonedaVertex c₁)) (L.app (op ⦋0⦌) F) :=
      Edge.mk (SSet.yonedaEquiv fMap)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← h10]
          have h0 : stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) =
              SSet.const (⟨stdSimplex.obj₀Equiv.symm 0, mem_horn22_vertex 0⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
            apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
          dsimp only [fMap, d, cospanOfSquare]
          rw [← Category.assoc, h0, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
          exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 0))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← h11]
          have h2 : stdSimplex.δ (0 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) =
              SSet.const (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
            apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
          dsimp only [fMap, d, cospanOfSquare]
          rw [← Category.assoc, h2, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
          exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 2))
    let hgEdge : Edge (L.app (op ⦋0⦌) (printedYonedaVertex c₂)) (L.app (op ⦋0⦌) F) :=
      Edge.mk (SSet.yonedaEquiv gMap)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← h01]
          have h1 : stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (0 : Fin 3) (by decide) =
              SSet.const (⟨stdSimplex.obj₀Equiv.symm 1, mem_horn22_vertex 1⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
            apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
          dsimp only [gMap, d, cospanOfSquare]
          rw [← Category.assoc, h1, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
          exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 1))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← h11]
          have h2 : stdSimplex.δ (0 : Fin 2) ≫ horn.ι 2 (0 : Fin 3) (by decide) =
              SSet.const (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
            apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
          dsimp only [gMap, d, cospanOfSquare]
          rw [← Category.assoc, h2, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
          exact congrArg (sq.app (op ⦋0⦌)) (horn22LeftConeIsoSquare_hom_vertex 2))
    -- Lift `hfEdge ≫ L(eFE)` and `hgEdge ≫ L(eFE)` to `P` via `E ∈ essImage R`.
    let eFEEdge : Edge F E := Edge.mk (SSet.yonedaEquiv eFE)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, heFESrc, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, heFETgt, SSet.yonedaEquiv_const])
    have heFELIso : IsIso ((mapHomotopyCategory L).map (HomotopyCategory.homMk eFEEdge)) := by
      have hEq : IsEquivalenceEdge (eFE ≫ L) :=
        isEquivalenceEdge_comp_L_of_mem_closure hPCol hAdj hS₀Loc heFES
      have hEd : (Edge.mk' (SSet.yonedaEquiv (eFE ≫ L))).edge = (eFEEdge.map L).edge := by
        rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl
      exact isIso_homMk_of_edge_eq _ _ hEd hEq
    obtain ⟨xE, ⟨exE⟩⟩ := (hS₀Loc E).1 hELoc
    obtain ⟨u₁, hu₁⟩ := exists_map_eq_of_adjunction_essImage
      (A := HomotopyCategory.mk (printedYonedaVertex c₁)) H hRff exE
      (HomotopyCategory.homMk hfEdge ≫ (mapHomotopyCategory L).map (HomotopyCategory.homMk eFEEdge))
    obtain ⟨u₂, hu₂⟩ := exists_map_eq_of_adjunction_essImage
      (A := HomotopyCategory.mk (printedYonedaVertex c₂)) H hRff exE
      (HomotopyCategory.homMk hgEdge ≫ (mapHomotopyCategory L).map (HomotopyCategory.homMk eFEEdge))
    obtain ⟨u₁Edge₀, hu₁Edge₀⟩ := exists_edge_of_homotopyCategory_hom u₁
    obtain ⟨u₂Edge₀, hu₂Edge₀⟩ := exists_edge_of_homotopyCategory_hom u₂
    let u₁Edge : Edge (printedYonedaVertex c₁) E := Edge.mk u₁Edge₀.edge u₁Edge₀.src_eq u₁Edge₀.tgt_eq
    let u₂Edge : Edge (printedYonedaVertex c₂) E := Edge.mk u₂Edge₀.edge u₂Edge₀.src_eq u₂Edge₀.tgt_eq
    have hu₁Edge : HomotopyCategory.homMk u₁Edge = u₁ := hu₁Edge₀
    have hu₂Edge : HomotopyCategory.homMk u₂Edge = u₂ := hu₂Edge₀
    -- Factor `u₁Edge` and `u₂Edge` through legs of `qP` at `d₁, d₂ : D₀ _⦋0⦌`, then join at `d₀`.
    have hy1μ : IsKappaCompactObject.{u + 1, u, u} μ (printedYonedaVertex c₁) :=
      PresheafPresentabilityUniversal.isKappaCompactObject_printedYonedaVertex C hμ_reg c₁
    have hy2μ : IsKappaCompactObject.{u + 1, u, u} μ (printedYonedaVertex c₂) :=
      PresheafPresentabilityUniversal.isKappaCompactObject_printedYonedaVertex C hμ_reg c₂
    obtain ⟨d₁, T₁, hT₁0, hT₁1⟩ := hy1μ.exists_triangle_along_filteredConeLeg hD₀Filt qP hqPCol hqPApex u₁Edge
    obtain ⟨d₂, T₂, hT₂0, hT₂1⟩ := hy2μ.exists_triangle_along_filteredConeLeg hD₀Filt qP hqPCol hqPApex u₂Edge
    obtain ⟨d₀, k₁, k₂, -⟩ := exists_upper_bound_of_isKappaFiltered hD₀Filt d₁ d₂
    let F_at (v : D₀ _⦋0⦌) : P _⦋0⦌ := (simplicialRightConeDiagram.app D₀ ≫ qP).app (op ⦋0⦌) v
    have hApexQ : qP.app (op ⦋0⦌) (simplicialRightConeVertex D₀) = E := by
      dsimp only [simplicialRightConeVertex]
      rw [← SSet.yonedaEquiv_comp]
      change SSet.yonedaEquiv (simplicialRightConePoint.app D₀ ≫ qP) = E
      rw [hqPApex, SSet.yonedaEquiv_const]
    let legAt (v : D₀ _⦋0⦌) : Edge (F_at v) E := Edge.mk
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const v) ≫ qP))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
            simplicialRightConeDiagram.app Δ[0] := by
          apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inl.symm
        rw [h1]
        change SSet.yonedaEquiv
          ((simplicialRightConeDiagram.app Δ[0] ≫ simplicialRightConeFunctor.map (SSet.const v)) ≫ qP) = _
        rw [← simplicialRightConeDiagram.naturality, Category.assoc]
        change SSet.yonedaEquiv (SSet.const v ≫ simplicialRightConeDiagram.app D₀ ≫ qP) = _
        rw [SSet.const_comp, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
            simplicialRightConePoint.app Δ[0] := by
          apply (Iso.comp_inv_eq _).2; exact simplicialJoinStdIso_zero_zero_inr.symm
        rw [h0]
        change SSet.yonedaEquiv
          ((simplicialRightConePoint.app Δ[0] ≫ simplicialRightConeFunctor.map (SSet.const v)) ≫ qP) = _
        rw [simplicialRightConePoint_comp_map, hqPApex, SSet.yonedaEquiv_const])
    have mkFactor {c : C _⦋0⦌} {uE : Edge (printedYonedaVertex c) E} {dv : D₀ _⦋0⦌}
        {T : (Δ[2] : SSet.{u + 1}) ⟶ P}
        (hT0 : stdSimplex.δ (0 : Fin 3) ≫ T =
          (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const dv) ≫ qP)
        (hT1 : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.yonedaEquiv.symm uE.edge)
        (k : Edge dv d₀) :
        ∃ β : Edge (printedYonedaVertex c) (F_at d₀),
          HomotopyCategory.homMk β ≫ HomotopyCategory.homMk (legAt d₀) =
            HomotopyCategory.homMk uE := by
      let u0 : Edge (printedYonedaVertex c) (F_at dv) :=
        Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
            have h12 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                stdSimplex.δ (2 : Fin 3) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
            rw [h12, Category.assoc, hT1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
              uE.src_eq])
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
            have h02 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                stdSimplex.δ (2 : Fin 3) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
            rw [h02, Category.assoc, hT0, stdSimplex.yonedaEquiv_δ_comp]
            exact (legAt dv).src_eq)
      have hTri : HomotopyCategory.homMk u0 ≫ HomotopyCategory.homMk (legAt dv) =
          HomotopyCategory.homMk uE :=
        HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.mk (SSet.yonedaEquiv T)
            (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT0]; rfl)
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, hT1, Equiv.apply_symm_apply]))
      have hCone := coneLeg_comp_homMk qP k
      -- `hCone` gives `homMk (k.map ...) ≫ homMk (legAt' d₀) = homMk (legAt' dv)` where `apex = qP(apex) = E`.
      have hLegEq (v : D₀ _⦋0⦌) :
          HomotopyCategory.homMk (legAt v) =
            HomotopyCategory.homMk (Edge.mk (legAt v).edge (legAt v).src_eq
              ((legAt v).tgt_eq.trans hApexQ.symm)) ≫
            eqToHom (congrArg HomotopyCategory.mk hApexQ) := by
        generalize hE : qP.app (op ⦋0⦌) (simplicialRightConeVertex D₀) = apex at hApexQ ⊢
        subst hApexQ; simp only [eqToHom_refl, Category.comp_id]; rfl
      obtain ⟨β₀, hβ₀⟩ := exists_edge_of_homotopyCategory_hom
        (HomotopyCategory.homMk u0 ≫ HomotopyCategory.homMk (k.map (simplicialRightConeDiagram.app D₀ ≫ qP)))
      let β : Edge (printedYonedaVertex c) (F_at d₀) := Edge.mk β₀.edge β₀.src_eq β₀.tgt_eq
      have hβ : HomotopyCategory.homMk β =
          HomotopyCategory.homMk u0 ≫ HomotopyCategory.homMk (k.map (simplicialRightConeDiagram.app D₀ ≫ qP)) :=
        hβ₀
      refine ⟨β, ?_⟩
      rw [hβ, Category.assoc, hLegEq d₀, ← Category.assoc (HomotopyCategory.homMk (k.map _))]
      dsimp only at hCone
      rw [show HomotopyCategory.homMk (k.map (simplicialRightConeDiagram.app D₀ ≫ qP)) ≫
          HomotopyCategory.homMk (Edge.mk (legAt d₀).edge (legAt d₀).src_eq
            ((legAt d₀).tgt_eq.trans hApexQ.symm)) =
          HomotopyCategory.homMk (Edge.mk (legAt dv).edge (legAt dv).src_eq
            ((legAt dv).tgt_eq.trans hApexQ.symm)) from hCone, ← hLegEq dv, hTri]
    obtain ⟨β₁, hβ₁⟩ := mkFactor hT₁0 hT₁1 k₁
    obtain ⟨β₂, hβ₂⟩ := mkFactor hT₂0 hT₂1 k₂
    -- `legAt d₀` is in `S`, so `L (legAt d₀)` is an iso, giving `φ : L(F_at d₀) ≅ L(F)`!
    have hLeg0Iso : IsIso ((mapHomotopyCategory L).map (HomotopyCategory.homMk (legAt d₀))) := by
      have hMem := (hD₀Vert d₀).2
      have hEq := isEquivalenceEdge_comp_L_of_mem_closure hPCol hAdj hS₀Loc hMem
      have hEd : (Edge.mk' (SSet.yonedaEquiv
          (((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const d₀) ≫ qP) ≫ L))).edge =
          ((legAt d₀).map L).edge := by
        rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl
      exact isIso_homMk_of_edge_eq _ _ hEd hEq
    let eFELIso := @asIso _ _ _ _ ((mapHomotopyCategory L).map (HomotopyCategory.homMk eFEEdge)) heFELIso
    let φHom : HomotopyCategory.mk (L.app (op ⦋0⦌) (F_at d₀)) ⟶ HomotopyCategory.mk (L.app (op ⦋0⦌) F) :=
      (mapHomotopyCategory L).map (HomotopyCategory.homMk (legAt d₀)) ≫ eFELIso.inv
    have hφIso : IsIso φHom := @IsIso.comp_isIso _ _ _ _ _ _ _ hLeg0Iso (Iso.isIso_inv eFELIso)
    obtain ⟨φEdge₀, hφEdge₀⟩ := exists_edge_of_homotopyCategory_hom φHom
    let φEdge : Edge (L.app (op ⦋0⦌) (F_at d₀)) (L.app (op ⦋0⦌) F) :=
      Edge.mk φEdge₀.edge φEdge₀.src_eq φEdge₀.tgt_eq
    have hφEdge : HomotopyCategory.homMk φEdge = φHom := hφEdge₀
    have hφEdgeIso : IsIso (HomotopyCategory.homMk φEdge) := by rw [hφEdge]; exact hφIso
    have hβ₁Comm : HomotopyCategory.homMk (β₁.map L) ≫ HomotopyCategory.homMk φEdge =
        HomotopyCategory.homMk hfEdge := by
      rw [hφEdge]
      dsimp only [φHom]
      exact (Category.assoc ((mapHomotopyCategory L).map (HomotopyCategory.homMk β₁))
        ((mapHomotopyCategory L).map (HomotopyCategory.homMk (legAt d₀))) eFELIso.inv).symm.trans (by
          rw [← (mapHomotopyCategory L).map_comp, hβ₁, hu₁Edge, hu₁]
          exact (Category.assoc (HomotopyCategory.homMk hfEdge) eFELIso.hom eFELIso.inv).trans
            ((congrArg (HomotopyCategory.homMk hfEdge ≫ ·) eFELIso.hom_inv_id).trans
              (Category.comp_id _)))
    have hβ₂Comm : HomotopyCategory.homMk (β₂.map L) ≫ HomotopyCategory.homMk φEdge =
        HomotopyCategory.homMk hgEdge := by
      rw [hφEdge]
      dsimp only [φHom]
      exact (Category.assoc ((mapHomotopyCategory L).map (HomotopyCategory.homMk β₂))
        ((mapHomotopyCategory L).map (HomotopyCategory.homMk (legAt d₀))) eFELIso.inv).symm.trans (by
          rw [← (mapHomotopyCategory L).map_comp, hβ₂, hu₂Edge, hu₂]
          exact (Category.assoc (HomotopyCategory.homMk hgEdge) eFELIso.hom eFELIso.inv).trans
            ((congrArg (HomotopyCategory.homMk hgEdge ≫ ·) eFELIso.hom_inv_id).trans
              (Category.comp_id _)))
    -- Build the cospan `dP : Λ[2, 2] ⟶ P` from `(β₁, β₂)` and take its pullback `sqP` in `P`!
    let β₁Map : (Δ[1] : SSet.{u + 1}) ⟶ P := SSet.yonedaEquiv.symm β₁.edge
    let β₂Map : (Δ[1] : SSet.{u + 1}) ⟶ P := SSet.yonedaEquiv.symm β₂.edge
    have hAgreeP : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ β₁Map) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ β₂Map) := by
      rw [← Category.assoc, lift_fst, ← Category.assoc, lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        β₁.tgt_eq, β₂.tgt_eq]
    let dP : (Λ[2, 2] : SSet.{u + 1}) ⟶ P :=
      lift (𝟙 (Λ[2, 2] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        horn22ProdGlue (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ β₁Map)
          (fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ β₂Map) hAgreeP
    have hdP1 : horn.ι 2 (1 : Fin 3) (by decide) ≫ dP = β₁Map := by
      dsimp only [dP]
      rw [← Category.assoc, show horn.ι 2 (1 : Fin 3) (by decide) ≫
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
          lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
            (horn.ι 2 (1 : Fin 3) (by decide) ▷ Δ[0]) from by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
        Category.assoc, horn22ProdGlue_ι₁, ← Category.assoc, lift_fst, Category.id_comp]
    have hdP0 : horn.ι 2 (0 : Fin 3) (by decide) ≫ dP = β₂Map := by
      dsimp only [dP]
      rw [← Category.assoc, show horn.ι 2 (0 : Fin 3) (by decide) ≫
          lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
          lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
            (horn.ι 2 (0 : Fin 3) (by decide) ▷ Δ[0]) from by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
        Category.assoc, horn22ProdGlue_ι₀, ← Category.assoc, lift_fst, Category.id_comp]
    obtain ⟨qLimP, hqLimPBase, hqLimPLim⟩ :=
      PresheafPresentabilityUniversal.admitsSmallLimits_printedPresheaves C dP
    let sqP : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ P := horn22LeftConeIsoSquare.inv ≫ qLimP
    have hsqP_hom : horn22LeftConeIsoSquare.hom ≫ sqP = qLimP := by
      dsimp only [sqP]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ qLimP) horn22LeftConeIsoSquare.hom_inv_id).trans (Category.id_comp qLimP))
    have hsqP : IsPullbackSquare sqP := by
      show IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ sqP)
      rw [hsqP_hom]; exact hqLimPLim
    have hcospanP : cospanOfSquare sqP = dP :=
      (congrArg (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u + 1}) ≫ ·) hsqP_hom).trans
        hqLimPBase
    -- Corners of `sqP` are `y(c₁), y(c₂), F_at d₀`, all `τ`-compact in `P`!
    have hsqP10 : sqP.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
        printedYonedaVertex c₁ := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) =
          SSet.const (⟨stdSimplex.obj₀Equiv.symm 0, mem_horn22_vertex 0⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
        apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
      have h1 : sqP.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) ≫ dP) := by
        rw [← hcospanP, ← Category.assoc (stdSimplex.δ (1 : Fin 2)), h0]
        dsimp only [cospanOfSquare]
        rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
        exact congrArg (sqP.app (op ⦋0⦌)) horn22LeftConeIsoSquare_hom_vertex0.symm
      rw [h1, hdP1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, β₁.src_eq]
    have hsqP01 : sqP.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
        printedYonedaVertex c₂ := by
      have h1' : stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (0 : Fin 3) (by decide) =
          SSet.const (⟨stdSimplex.obj₀Equiv.symm 1, mem_horn22_vertex 1⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
        apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
      have h1 : sqP.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ horn.ι 2 (0 : Fin 3) (by decide) ≫ dP) := by
        rw [← hcospanP, ← Category.assoc (stdSimplex.δ (1 : Fin 2)), h1']
        dsimp only [cospanOfSquare]
        rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
        exact congrArg (sqP.app (op ⦋0⦌)) horn22LeftConeIsoSquare_hom_vertex1.symm
      rw [h1, hdP0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, β₂.src_eq]
    have hsqP11 : sqP.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
        F_at d₀ := by
      have h2' : stdSimplex.δ (0 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) =
          SSet.const (⟨stdSimplex.obj₀Equiv.symm 2, mem_horn22_vertex 2⟩ : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) := by
        apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply stdSimplex.ext; intro i; fin_cases i; rfl
      have h1 : sqP.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn.ι 2 (1 : Fin 3) (by decide) ≫ dP) := by
        rw [← hcospanP, ← Category.assoc (stdSimplex.δ (0 : Fin 2)), h2']
        dsimp only [cospanOfSquare]
        rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
        exact congrArg (sqP.app (op ⦋0⦌)) horn22LeftConeIsoSquare_hom_vertex2.symm
      rw [h1, hdP1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, β₁.tgt_eq]
    -- By Section 3, `sqP(0, 0) ∈ P^τ`, hence `L(sqP(0, 0)) ∈ X^τ`!
    have hsqP00_P : IsKappaCompactObject.{u + 1, u, u} τ
        (sqP.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) :=
      hκP hτ (hκP_μ.trans hμτ) sqP hsqP
        (hsqP10 ▸ PresheafPresentabilityUniversal.isKappaCompactObject_printedYonedaVertex C hτ c₁)
        (hsqP01 ▸ PresheafPresentabilityUniversal.isKappaCompactObject_printedYonedaVertex C hτ c₂)
        (hsqP11 ▸ (hD₀Vert d₀).1)
    have hsqPL_comp : IsKappaCompactObject.{u + 1, u, u} τ
        ((sqP ≫ L).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) :=
      hL_pres_τ hsqP00_P
    have hsqPL : IsPullbackSquare (sqP ≫ L) :=
      UniversalToposSheafMorphisms.isPullbackSquare_postcomp_of_isLeftExact hL hsqP
    -- Compare `cospanOfSquare (sqP ≫ L) = dP ≫ L` with `cospanOfSquare sq = d`!
    have hcospanPL : cospanOfSquare (sqP ≫ L) = dP ≫ L := by
      change (cospanOfSquare sqP) ≫ L = dP ≫ L
      rw [hcospanP]
    obtain ⟨eCospan⟩ := exists_cospan_iso_of_target_iso (β₁.map L) (β₂.map L) hfEdge hgEdge φEdge
      hφEdgeIso hβ₁Comm hβ₂Comm (cospanOfSquare (sqP ≫ L)) (cospanOfSquare sq)
      (by rw [hcospanPL, ← Category.assoc, hdP1]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      (by rw [hcospanPL, ← Category.assoc, hdP0]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      (by exact (Equiv.symm_apply_apply SSet.yonedaEquiv fMap).symm)
      (by exact (Equiv.symm_apply_apply SSet.yonedaEquiv gMap).symm)
    obtain ⟨hRet⟩ := nonempty_retract_pullback_of_cospan_retract hX hsq hsqPL
      ⟨eCospan.inv, eCospan.hom, eCospan.inv_hom_id⟩
    exact hsqPL_comp.of_retract hRet
  -- Substep 4b: Pullback of `L(y(c₁)) ⟶ L(F) ⟵ B` is `τ`-compact for `F ∈ P^τ` and `B ∈ X^τ`.
  have hRepGen : ∀ (c₁ : C _⦋0⦌) (F : P _⦋0⦌),
      IsKappaCompactObject.{u + 1, u, u} τ F →
      ∀ sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare sq →
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
          L.app (op ⦋0⦌) (printedYonedaVertex c₁) →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) →
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
          L.app (op ⦋0⦌) F →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
    intro c₁ F hF sq hsq h10 hB h11
    -- Swap `sq` so `B` is at `(1, 0)` and `L(y(c₁))` is at `(0, 1)`.
    let sqS := (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ sq
    have hsqS : IsPullbackSquare sqS := (isPullbackSquare_swap sq).2 hsq
    obtain ⟨K, hKSmall, hKCard, qP, hqPCol, hqPVert, ⟨hRetB⟩⟩ :=
      exists_retract_L_smallRepresentableColimit hAdj hR hτ _ hB
    obtain ⟨sq', hsq', hsq'10, hsq'01, hsq'11, ⟨hRetPb⟩⟩ :=
      exists_pullback_retract_left hX sqS hsqS hRetB
    have hsq'Comp : IsKappaCompactObject.{u + 1, u, u} τ
        (sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
      refine isKappaCompactObject_pullback_of_colimit_left hX hτ hKCard sq' hsq'
        (qP ≫ L) (hAdj.isColimitDiagram_comp qP hqPCol) ?_ ?_
      · rw [← Category.assoc, show simplicialRightConePoint.app K ≫ qP =
            SSet.const (colimitConeApex qP) by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl,
          SSet.const_comp, hsq'10]
      · intro k sqk hsqk hk10 hk01 hk11
        obtain ⟨c₂, hc₂⟩ := hqPVert k
        let sqkS := (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ sqk
        have hsqkS : IsPullbackSquare sqkS := (isPullbackSquare_swap sqk).2 hsqk
        exact hRepRep c₁ c₂ F hF sqkS hsqkS
          (hk01.trans (hsq'01.trans h10))
          (hk10.trans (by
            rw [← Category.assoc]
            change L.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ qP).app (op ⦋0⦌) k) = _
            rw [hc₂]))
          (hk11.trans (hsq'11.trans h11))
    exact hsq'Comp.of_retract hRetPb
  -- Substep 4c: Pullback of `A ⟶ L(F) ⟵ B` is `τ`-compact for `F ∈ P^τ` and `A, B ∈ X^τ`.
  have hGenGenF : ∀ (F : P _⦋0⦌),
      IsKappaCompactObject.{u + 1, u, u} τ F →
      ∀ sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare sq →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) →
        sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) =
          L.app (op ⦋0⦌) F →
        IsKappaCompactObject.{u + 1, u, u} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
    intro F hF sq hsq hA hB h11
    obtain ⟨K, hKSmall, hKCard, qP, hqPCol, hqPVert, ⟨hRetA⟩⟩ :=
      exists_retract_L_smallRepresentableColimit hAdj hR hτ _ hA
    obtain ⟨sq', hsq', hsq'10, hsq'01, hsq'11, ⟨hRetPb⟩⟩ :=
      exists_pullback_retract_left hX sq hsq hRetA
    have hsq'Comp : IsKappaCompactObject.{u + 1, u, u} τ
        (sq'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
      refine isKappaCompactObject_pullback_of_colimit_left hX hτ hKCard sq' hsq'
        (qP ≫ L) (hAdj.isColimitDiagram_comp qP hqPCol) ?_ ?_
      · rw [← Category.assoc, show simplicialRightConePoint.app K ≫ qP =
            SSet.const (colimitConeApex qP) by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl,
          SSet.const_comp, hsq'10]
      · intro k sqk hsqk hk10 hk01 hk11
        obtain ⟨c₁, hc₁⟩ := hqPVert k
        exact hRepGen c₁ F hF sqk hsqk
          (hk10.trans (by
            rw [← Category.assoc]
            change L.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ qP).app (op ⦋0⦌) k) = _
            rw [hc₁]))
          (hk01.symm ▸ hsq'01.symm ▸ hB)
          (hk11.trans (hsq'11.trans h11))
    exact hsq'Comp.of_retract hRetPb
  -- Substep 4d: General pullback `A ×_Z B` for `A, B, Z ∈ X^τ`!
  intro sq hsq hA hB hZ
  obtain ⟨K, hKSmall, hKCard, qP, hqPCol, hqPVert, ⟨hRetZ⟩⟩ :=
    exists_retract_L_smallRepresentableColimit hAdj hR hτ _ hZ
  have hPτ : HasSmallKappaFilteredColimits.{u + 1, u, u} P τ :=
    ⟨inferInstance, hτ, fun _ d ↦ hPCol d⟩
  have hF_comp : IsKappaCompactObject.{u + 1, u, u} τ (colimitConeApex qP) := by
    refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hPτ hKCard qP hqPCol fun k ↦ ?_
    obtain ⟨c, hc⟩ := hqPVert k
    rw [hc]
    exact PresheafPresentabilityUniversal.isKappaCompactObject_printedYonedaVertex C hτ c
  obtain ⟨sq', hsq', hsq'10, hsq'01, hsq'11, ⟨hRetPb⟩⟩ :=
    exists_pullback_retract_target hX sq hsq hRetZ
  exact (hGenGenF (colimitConeApex qP) hF_comp sq' hsq' (hsq'10.symm ▸ hA) (hsq'01.symm ▸ hB)
    hsq'11).of_retract hRetPb

end

end HigherToposTheory
