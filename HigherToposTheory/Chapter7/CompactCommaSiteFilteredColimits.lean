module

public import HigherToposTheory.Chapter7.CompactCommaSiteIndex
public import HigherToposTheory.Chapter7.CompactCommaFiniteColimits
public import HigherToposTheory.Chapter7.EvaluatedLeftFibrationColimitCones

import HigherToposTheory.Chapter6.OriginalHemispherePresheafExactness
import all HigherToposTheory.Chapter3.CocartesianSliceExponentials
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import all HigherToposTheory.Chapter7.EvaluatedLeftFibrationColimitCones

/-!
# Filtered evaluated compact comma colimits

The actual opposite-site model of the compact comma has small filtered
models of its strict fibers. The universal space diagrams on these fibers
have left exact stages and supply the pointwise cone families for the
presheaf comparison.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over every vertex of the opposite-site model, a small filtered shape
is categorically equivalent to both the strict fiber of that model and the
original compact comma at the corresponding base object. The same shape
gives the filtered cone family for the actual universal space-diagram
evaluation on that fiber. -/
theorem exists_compactArrowPointComma_filteredOppositeSiteIndex
    {Y S : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (i : S ⟶ Y) :
    let p := pullback.snd (compactArrowPointCommaBase Y F) i
    ∃ (χ : S.op ⟶ catInfinity.{u}) (J : SSet.{u + 1}) (q : J ⟶ S.op),
      ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ) ∧
      ClassifiesLargeCocartesianFibration q χ ∧
      ∀ s : S.op _⦋0⦌, ∃ (K : SSet.{u + 1}) (hK : FunctorToTypes.Small.{u} K)
        (k : K ⟶ pullback q (SSet.const (X := Δ[0]) s))
        (k₀ : K ⟶ pullback (compactArrowPointCommaBase Y F)
          (SSet.const (X := Δ[0]) (i.app (op ⦋0⦌) (opObjEquiv s)))),
        categoricalEquivalences k ∧ categoricalEquivalences k₀ ∧ IsFiltered K ∧
        letI := hK
        let r := k ≫ pullback.fst q (SSet.const s)
        ∃ P : FilteredSpaceColimitConeFamily ((pre r).app spaces.{u} ≫ spaceColimitFunctor K),
          P.shape = K := by
  intro p
  obtain ⟨χ, J, q, hp, hq, hTransport⟩ := exists_compactArrowPointComma_oppositeSiteIndex hY F i
  refine ⟨χ, J, q, hp, hq, fun s ↦ ?_⟩
  let v := opObjEquiv s
  let a : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const v
  let e : (Δ[1] : SSet.{u + 1}) ⟶ S := SSet.const v
  let b : (Δ[0] : SSet.{u + 1}) ⟶ S.op := SSet.const s
  have endpoint_const {B : SSet.{u + 1}} (x : B _⦋0⦌) (j : Fin 2) :
      edgeEndpointPoint (SSet.const (X := Δ[1]) x) j = SSet.const (X := Δ[0]) x := by
    fin_cases j
    · change edgeEndpointPoint (SSet.const (X := Δ[1]) x) 0 = _
      rw [edgeEndpointPoint_zero, SSet.comp_const]
    · change edgeEndpointPoint (SSet.const (X := Δ[1]) x) 1 = _
      rw [edgeEndpointPoint_one, SSet.comp_const]
  have he (j : Fin 2) : edgeEndpointPoint e j = a := endpoint_const v j
  have hop : opEdgeMap e = (SSet.const s : (Δ[1] : SSet.{u + 1}) ⟶ S.op) := by
    change opEdgeMap (SSet.const (X := Δ[1]) (opObjEquiv s)) = SSet.const s
    rw [CocartesianSliceExponentials.opEdgeMap_const, Equiv.symm_apply_apply]
  have he' (j : Fin 2) : edgeEndpointPoint (opEdgeMap e) j = b := hop ▸ endpoint_const s j
  let : InnerFibration p := hp.1.innerFibration
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq.1 |>.1
  let (j : Fin 2) : (pullback p (edgeEndpointPoint e j)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  let (j : Fin 2) : (pullback q (edgeEndpointPoint (opEdgeMap e) j)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q _)
  obtain ⟨r, hr⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp.1)
  obtain ⟨l, hl⟩ := (IntervalCorrespondence.ofEdge q (opEdgeMap e)).exists_isAssociatedLeft
    (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q (opEdgeMap e)) hq.1)
  obtain ⟨g, -, hg, -, -⟩ := hTransport e hr hl
  have hg' : ∃ g : pullback p a ⟶ pullback q b, categoricalEquivalences g := by
    rw [← he 1, ← he' 0]
    exact ⟨g, hg⟩
  obtain ⟨g, hg⟩ := hg'
  let : (pullback p a).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback q b).Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  obtain ⟨g', hg'⟩ := exists_equivalence_inverse g (.of_categoricalEquivalences _ hg)
  obtain ⟨A, k, hk⟩ := hq.exists_fiber_equivalence b
  let K := (SSet.uliftFunctor.{u + 1, u}).obj A.1
  let : K.Quasicategory := (quasicategory_ulift_iff _).2 A.2
  let hkSmall : FunctorToTypes.Small.{u} K :=
    fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} (A.1.obj d)))
  let k₁ := k ≫ g' ≫ (pullbackLeftPullbackSndIso (compactArrowPointCommaBase Y F) i a).hom
  let t : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const (i.app (op ⦋0⦌) v)
  have hb : a ≫ i = t := SSet.const_comp v i
  have hPb : pullback (compactArrowPointCommaBase Y F) (a ≫ i) =
      pullback (compactArrowPointCommaBase Y F) t :=
    congrArg (fun z ↦ pullback (compactArrowPointCommaBase Y F) z) hb
  let k₀ : K ⟶ pullback (compactArrowPointCommaBase Y F) t := k₁ ≫ eqToHom hPb
  have hk₀ : categoricalEquivalences k₀ :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.comp_mem _ _
      hk.categoricalEquivalences (categoricalEquivalences.comp_mem _ _ hg'.categoricalEquivalences
        (categoricalEquivalences.of_isIso _))) (categoricalEquivalences.of_isIso _)
  let : InnerFibration (compactArrowPointCommaBase Y F) :=
    (isCartesianFibration_compactArrowPointCommaBase hY F).innerFibration
  let : (pullback (compactArrowPointCommaBase Y F) t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have hFinite := admitsFiniteColimits_compactCommaFiber hY (i.app (op ⦋0⦌) v) F
  have hFiltered : IsFiltered (pullback (compactArrowPointCommaBase Y F) t) :=
    (isFiltered_iff _).2 ⟨inferInstance, fun B hB d ↦ by
      let : B.Finite := hB
      obtain ⟨c, hc, _⟩ := hFinite B d
      exact ⟨c, hc⟩⟩
  have hK : IsFiltered K := (isKappaFiltered_iff_of_categoricalEquivalence hk₀).2 hFiltered
  refine ⟨K, hkSmall, k, k₀, hk.categoricalEquivalences, hk₀, hK, ?_⟩
  let r := k ≫ pullback.fst q b
  refine ⟨FilteredSpaceColimitConeFamily.of_evaluatedDiagrams hK ((pre r).app spaces.{u})
    (fun x ↦ ?_) (.refl _), rfl⟩
  rw [evalAtVertex_pre]
  exact RelativeHomotopyBoundary.isLeftExact_evalAtVertex_spaces _ _

end HigherToposTheory
