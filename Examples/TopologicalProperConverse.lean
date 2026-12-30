module

import HigherToposTheory.Chapter7.TopologicalProperConverse
import Mathlib.Topology.Constructions.SumProd

/-!
# Examples for `HigherToposTheory.Chapter7.TopologicalProperConverse`

Exercises the corrected point-set proper-map converse (HTT Remark 7.3.1.17 / Hub `#3240`):

1. **Positive non-identity, non-locally-closed-point witness (`twoSheetProjHom`)**:
   The two-copy disjoint union projection
   `CofiniteNatSobrification ⊕ CofiniteNatSobrification → CofiniteNatSobrification` has quasi-sober
   source (`GenericClosed`), `T₀` target whose generic point `generic` is **not locally closed**,
   two-point fibers (so not injective / not a homeomorphism), and directly verified
   `FilteredClosedImage` and `ClosedFrobenius`. Applying `isUniversallyClosed_of_filtered_frobenius`
   and `closed_and_compact_fibers` yields universal closedness and compact fibers, which we also
   evaluate on a non-identity base change `swapZeroOne` moving the two-point fiber from `point 0`
   to `point 1`.
2. **Open-site bijection non-homeomorphism witness (`indiscreteCollapse`)**:
   `IndiscreteTwo.{0} → PUnit.{1}` has bijective `Opens.comap` and is surjective (with two-point
   fiber and non-`T₀` source), so `isUniversallyClosed_iff_surjective_of_bijective_opensComap`
   certifies `IsUniversallyClosed`.
3. **Sharp negative controls (`indiscretePointMap`, `cofiniteSobrificationInclusion`)**:
   Invokes `exists_sharpness_witnesses_without_t0_or_genericClosed` showing neither `T0Space Y` nor
   `GenericClosed X` can be dropped even when `FilteredClosedImage`, `ClosedFrobenius`, and
   bijective `Opens.comap` all hold.
4. **Symbolic-universe downstream `module` check**:
   Verifies `isProperMap_iff_filtered_frobenius` and `isUniversallyClosed_iff_filtered_frobenius`
   elaborate cleanly at symbolic universes `{u v}` from a separate downstream `module`.
-/

open Set Topology CategoryTheory Limits
open HigherToposTheory.TopologicalProperMaps
open HigherToposTheory.TopologicalProperConverse

namespace TopologicalProperConverseExamples

noncomputable section

/-! ### 1. Positive two-sheet projection over `CofiniteNatSobrification` -/

private abbrev Base := CofiniteNatSobrification
private abbrev TwoSheet := Base ⊕ Base

private def twoSheetProj : TwoSheet → Base := Sum.elim id id

private theorem continuous_twoSheetProj : Continuous twoSheetProj :=
  continuous_sum_dom.2 ⟨continuous_id, continuous_id⟩

private def twoSheetProjHom : TopCat.of TwoSheet ⟶ TopCat.of Base :=
  TopCat.ofHom ⟨twoSheetProj, continuous_twoSheetProj⟩

private theorem genericClosed_twoSheet : GenericClosed TwoSheet := by
  intro D hIrr hClosed
  have hLClosed : IsClosed (range (Sum.inl : Base → TwoSheet)) := isClosed_range_inl
  have hRClosed : IsClosed (range (Sum.inr : Base → TwoSheet)) := isClosed_range_inr
  have hCov : D ⊆ range (Sum.inl : Base → TwoSheet) ∪ range (Sum.inr : Base → TwoSheet) := by
    intro x _
    cases x with
    | inl y => exact Or.inl ⟨y, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩
  rcases isPreirreducible_iff_isClosed_union_isClosed.1 hIrr.2 _ _ hLClosed hRClosed hCov with
    hSubL | hSubR
  · let A : Set Base := Sum.inl ⁻¹' D
    have hAClosed : IsClosed A := hClosed.preimage continuous_inl
    have hDImg : Sum.inl '' A = D := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        rcases hSubL hx with ⟨y, rfl⟩
        exact ⟨y, hx, rfl⟩
    have hAIrr : IsIrreducible A := by
      refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 ?_⟩
      · obtain ⟨x, hx⟩ := hIrr.nonempty
        rcases hSubL hx with ⟨y, rfl⟩
        exact ⟨y, hx⟩
      · intro B₁ B₂ hB₁ hB₂ hAB
        have hDB : D ⊆ (Sum.inl '' B₁) ∪ (Sum.inl '' B₂) := by
          rw [← hDImg, ← image_union]
          exact image_mono hAB
        have hC₁ : IsClosed (Sum.inl '' B₁ : Set TwoSheet) :=
          Topology.IsClosedEmbedding.inl.isClosedMap _ hB₁
        have hC₂ : IsClosed (Sum.inl '' B₂ : Set TwoSheet) :=
          Topology.IsClosedEmbedding.inl.isClosedMap _ hB₂
        rcases isPreirreducible_iff_isClosed_union_isClosed.1 hIrr.2 _ _ hC₁ hC₂ hDB with
          h1 | h2
        · left
          intro y hy
          have hmem := h1 hy
          rcases hmem with ⟨z, hz, hzeq⟩
          exact Sum.inl.inj hzeq ▸ hz
        · right
          intro y hy
          have hmem := h2 hy
          rcases hmem with ⟨z, hz, hzeq⟩
          exact Sum.inl.inj hzeq ▸ hz
    obtain ⟨y, hy⟩ := (genericClosed_of_quasiSober (X := Base)) A hAIrr hAClosed
    refine ⟨Sum.inl y, ?_⟩
    rw [← hDImg, ← hy, ← image_singleton, Topology.IsClosedEmbedding.inl.closure_image_eq]
  · let A : Set Base := Sum.inr ⁻¹' D
    have hAClosed : IsClosed A := hClosed.preimage continuous_inr
    have hDImg : Sum.inr '' A = D := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        rcases hSubR hx with ⟨y, rfl⟩
        exact ⟨y, hx, rfl⟩
    have hAIrr : IsIrreducible A := by
      refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 ?_⟩
      · obtain ⟨x, hx⟩ := hIrr.nonempty
        rcases hSubR hx with ⟨y, rfl⟩
        exact ⟨y, hx⟩
      · intro B₁ B₂ hB₁ hB₂ hAB
        have hDB : D ⊆ (Sum.inr '' B₁) ∪ (Sum.inr '' B₂) := by
          rw [← hDImg, ← image_union]
          exact image_mono hAB
        have hC₁ : IsClosed (Sum.inr '' B₁ : Set TwoSheet) :=
          Topology.IsClosedEmbedding.inr.isClosedMap _ hB₁
        have hC₂ : IsClosed (Sum.inr '' B₂ : Set TwoSheet) :=
          Topology.IsClosedEmbedding.inr.isClosedMap _ hB₂
        rcases isPreirreducible_iff_isClosed_union_isClosed.1 hIrr.2 _ _ hC₁ hC₂ hDB with
          h1 | h2
        · left
          intro y hy
          have hmem := h1 hy
          rcases hmem with ⟨z, hz, hzeq⟩
          exact Sum.inr.inj hzeq ▸ hz
        · right
          intro y hy
          have hmem := h2 hy
          rcases hmem with ⟨z, hz, hzeq⟩
          exact Sum.inr.inj hzeq ▸ hz
    obtain ⟨y, hy⟩ := (genericClosed_of_quasiSober (X := Base)) A hAIrr hAClosed
    refine ⟨Sum.inr y, ?_⟩
    rw [← hDImg, ← hy, ← image_singleton, Topology.IsClosedEmbedding.inr.closure_image_eq]

private theorem twoSheetProj_image (D : Set TwoSheet) :
    twoSheetProj '' D = (Sum.inl ⁻¹' D) ∪ (Sum.inr ⁻¹' D) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | inl z => exact Or.inl hx
    | inr z => exact Or.inr hx
  · rintro (hy | hy)
    · exact ⟨Sum.inl y, hy, rfl⟩
    · exact ⟨Sum.inr y, hy, rfl⟩

private theorem closure_twoSheetProj_image_of_isClosed {D : Set TwoSheet} (hD : IsClosed D) :
    closure (twoSheetProj '' D) = (Sum.inl ⁻¹' D) ∪ (Sum.inr ⁻¹' D) := by
  rw [twoSheetProj_image]
  exact ((hD.preimage continuous_inl).union (hD.preimage continuous_inr)).closure_eq

/-- Direct non-circular verification of `FilteredClosedImage twoSheetProj`. -/
private theorem filteredClosedImage_twoSheetProj : FilteredClosedImage twoSheetProj := by
  intro S _ hdir hcls y hmem
  by_cases hAllL : ∀ D ∈ S, Sum.inl y ∈ D
  · exact subset_closure ⟨Sum.inl y, mem_sInter.2 hAllL, rfl⟩
  · push Not at hAllL
    obtain ⟨A, hAS, hAnL⟩ := hAllL
    have hAllR : ∀ D ∈ S, Sum.inr y ∈ D := by
      intro D hDS
      obtain ⟨E, hES, hEA, hED⟩ := hdir A hAS D hDS
      have hyE := hmem E hES
      rw [closure_twoSheetProj_image_of_isClosed (hcls E hES)] at hyE
      rcases hyE with hyEL | hyER
      · exact False.elim (hAnL (hEA hyEL))
      · exact hED hyER
    exact subset_closure ⟨Sum.inr y, mem_sInter.2 hAllR, rfl⟩

/-- Direct non-circular verification of `ClosedFrobenius twoSheetProj`. -/
private theorem closedFrobenius_twoSheetProj : ClosedFrobenius twoSheetProj := by
  intro D hD V hV
  have hDV : IsClosed (D ∩ (twoSheetProj ⁻¹' V)ᶜ) :=
    hD.inter (hV.preimage continuous_twoSheetProj).isClosed_compl
  rw [closure_twoSheetProj_image_of_isClosed hDV, closure_twoSheetProj_image_of_isClosed hD]
  ext y
  simp only [mem_union, mem_preimage, mem_inter_iff, mem_compl_iff, twoSheetProj, Sum.elim_inl,
    Sum.elim_inr, id_eq]
  tauto

private theorem isUniversallyClosed_twoSheetProjHom :
    IsUniversallyClosed twoSheetProjHom :=
  isUniversallyClosed_of_filtered_frobenius twoSheetProjHom
    genericClosed_twoSheet filteredClosedImage_twoSheetProj closedFrobenius_twoSheetProj

private theorem closed_and_compact_fibers_twoSheetProj :
    IsClosedMap twoSheetProj ∧ ∀ y : Base, IsCompact (twoSheetProj ⁻¹' {y}) :=
  closed_and_compact_fibers continuous_twoSheetProj
    genericClosed_twoSheet filteredClosedImage_twoSheetProj closedFrobenius_twoSheetProj

private def swapZeroOneFun : Base → Base
  | ⟨none⟩ => CofiniteNatSobrification.generic
  | ⟨some 0⟩ => CofiniteNatSobrification.point 1
  | ⟨some 1⟩ => CofiniteNatSobrification.point 0
  | ⟨some n⟩ => CofiniteNatSobrification.point n

private theorem continuous_swapZeroOneFun : Continuous swapZeroOneFun := by
  rw [continuous_def]
  intro U hU
  rw [CofiniteNatSobrification.isOpen_iff]
  rcases (CofiniteNatSobrification.isOpen_iff U).1 hU with rfl | ⟨hUg, hUf⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨hUg, ?_⟩
    let sw : ℕ → ℕ
      | 0 => 1
      | 1 => 0
      | n => n
    have hSub : {n : ℕ | CofiniteNatSobrification.point n ∉ swapZeroOneFun ⁻¹' U} ⊆
        sw '' {m : ℕ | CofiniteNatSobrification.point m ∉ U} := by
      intro n hn
      refine ⟨sw n, ?_, ?_⟩
      · match n with
        | 0 => exact hn
        | 1 => exact hn
        | n + 2 => exact hn
      · match n with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => rfl
    exact (hUf.image sw).subset hSub

private def swapZeroOne : TopCat.of Base ⟶ TopCat.of Base :=
  TopCat.ofHom ⟨swapZeroOneFun, continuous_swapZeroOneFun⟩

private def movedLeftLift : ↑(pullback swapZeroOne twoSheetProjHom : TopCat.{0}) :=
  (TopCat.pullbackIsoProdSubtype swapZeroOne twoSheetProjHom).inv
    ⟨(CofiniteNatSobrification.point 1, Sum.inl (CofiniteNatSobrification.point 0)), rfl⟩

private def movedRightLift : ↑(pullback swapZeroOne twoSheetProjHom : TopCat.{0}) :=
  (TopCat.pullbackIsoProdSubtype swapZeroOne twoSheetProjHom).inv
    ⟨(CofiniteNatSobrification.point 1, Sum.inr (CofiniteNatSobrification.point 0)), rfl⟩

/-! ### 2. Open-site bijection positive non-homeomorphism witness -/

private def indiscreteCollapse : TopCat.of IndiscreteTwo.{0} ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩

private theorem bijective_opensComap_indiscreteCollapse :
    Function.Bijective (TopologicalSpace.Opens.comap indiscreteCollapse.hom) := by
  constructor
  · intro U V hUV
    by_cases hU : PUnit.unit ∈ (U : Set PUnit.{1}) <;>
      by_cases hV : PUnit.unit ∈ (V : Set PUnit.{1})
    · ext ⟨⟩; exact ⟨fun _ ↦ hV, fun _ ↦ hU⟩
    · exfalso
      have hMem : (⟨false⟩ : IndiscreteTwo.{0}) ∈
          (TopologicalSpace.Opens.comap indiscreteCollapse.hom U : Set _) := hU
      rw [hUV] at hMem
      exact hV hMem
    · exfalso
      have hMem : (⟨false⟩ : IndiscreteTwo.{0}) ∈
          (TopologicalSpace.Opens.comap indiscreteCollapse.hom V : Set _) := hV
      rw [← hUV] at hMem
      exact hU hMem
    · ext ⟨⟩; exact ⟨fun h ↦ False.elim (hU h), fun h ↦ False.elim (hV h)⟩
  · intro U
    rcases (indiscreteTwo_isOpen_iff (U : Set IndiscreteTwo.{0})).1 U.isOpen with hEmpty | hUniv
    · refine ⟨⊥, ?_⟩
      apply SetLike.ext'
      exact hEmpty.symm
    · refine ⟨⊤, ?_⟩
      apply SetLike.ext'
      exact hUniv.symm

private theorem isUniversallyClosed_indiscreteCollapse :
    IsUniversallyClosed indiscreteCollapse :=
  (isUniversallyClosed_iff_surjective_of_bijective_opensComap indiscreteCollapse
    bijective_opensComap_indiscreteCollapse).2 (fun ⟨⟩ ↦ ⟨⟨false⟩, rfl⟩)

/-! ### 3. Combined positive, moving base-change, and sharp negative witness -/

example :
    -- Positive two-sheet sober projection over non-locally-closed target
    ¬ IsLocallyClosed ({CofiniteNatSobrification.generic} : Set Base) ∧
      IsUniversallyClosed twoSheetProjHom ∧
      IsClosedMap (pullback.fst swapZeroOne twoSheetProjHom) ∧
      pullback.fst swapZeroOne twoSheetProjHom movedLeftLift = CofiniteNatSobrification.point 1 ∧
      pullback.snd swapZeroOne twoSheetProjHom movedLeftLift =
        Sum.inl (CofiniteNatSobrification.point 0) ∧
      pullback.fst swapZeroOne twoSheetProjHom movedRightLift = CofiniteNatSobrification.point 1 ∧
      pullback.snd swapZeroOne twoSheetProjHom movedRightLift =
        Sum.inr (CofiniteNatSobrification.point 0) ∧
      movedLeftLift ≠ movedRightLift ∧
      IsCompact (twoSheetProj ⁻¹' {CofiniteNatSobrification.generic}) ∧
    -- Open-site bijection non-homeomorphism
      (¬ T0Space IndiscreteTwo.{0} ∧ IsUniversallyClosed indiscreteCollapse ∧
        indiscreteCollapse ⟨false⟩ = indiscreteCollapse ⟨true⟩ ∧
        (⟨false⟩ : IndiscreteTwo.{0}) ≠ ⟨true⟩) ∧
    -- Sharpness counterexamples (missing T₀ or missing GenericClosed)
      (¬ IsUniversallyClosed (TopCat.ofHom indiscretePointMap.{0}) ∧
        ¬ IsUniversallyClosed (TopCat.ofHom cofiniteSobrificationInclusion)) := by
  have hPbClosed : IsClosedMap (pullback.fst swapZeroOne twoSheetProjHom) :=
    isUniversallyClosed_twoSheetProjHom (pullback.snd swapZeroOne twoSheetProjHom) swapZeroOne
      (pullback.fst swapZeroOne twoSheetProjHom)
      (IsPullback.of_hasPullback swapZeroOne twoSheetProjHom)
  have hL1 :
      pullback.fst swapZeroOne twoSheetProjHom movedLeftLift = CofiniteNatSobrification.point 1 :=
    TopCat.pullbackIsoProdSubtype_inv_fst_apply swapZeroOne twoSheetProjHom _
  have hL2 :
      pullback.snd swapZeroOne twoSheetProjHom movedLeftLift =
        Sum.inl (CofiniteNatSobrification.point 0) :=
    TopCat.pullbackIsoProdSubtype_inv_snd_apply swapZeroOne twoSheetProjHom _
  have hR1 :
      pullback.fst swapZeroOne twoSheetProjHom movedRightLift = CofiniteNatSobrification.point 1 :=
    TopCat.pullbackIsoProdSubtype_inv_fst_apply swapZeroOne twoSheetProjHom _
  have hR2 :
      pullback.snd swapZeroOne twoSheetProjHom movedRightLift =
        Sum.inr (CofiniteNatSobrification.point 0) :=
    TopCat.pullbackIsoProdSubtype_inv_snd_apply swapZeroOne twoSheetProjHom _
  have hDistinct : movedLeftLift ≠ movedRightLift := by
    intro hEq
    have hSnd := hL2.symm.trans
      ((congrArg (pullback.snd swapZeroOne twoSheetProjHom) hEq).trans hR2)
    exact Sum.inl_ne_inr hSnd
  have hIndDistinct : (⟨false⟩ : IndiscreteTwo.{0}) ≠ ⟨true⟩ := fun h ↦
    Bool.false_ne_true (congrArg IndiscreteTwo.val h)
  have hSharp := exists_sharpness_witnesses_without_t0_or_genericClosed
  exact ⟨CofiniteNatSobrification.not_isLocallyClosed_generic,
    isUniversallyClosed_twoSheetProjHom,
    hPbClosed, hL1, hL2, hR1, hR2, hDistinct,
    closed_and_compact_fibers_twoSheetProj.2 CofiniteNatSobrification.generic,
    ⟨not_t0Space_indiscreteTwo, isUniversallyClosed_indiscreteCollapse, rfl, hIndDistinct⟩,
    ⟨hSharp.1.2.2.2.2, hSharp.2.2.2.2.2⟩⟩

/-! ### 4. Symbolic-universe downstream visibility check -/

universe u v

example {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [T0Space Y] {p : X → Y} (hp : Continuous p) :
    IsProperMap p ↔ FilteredClosedImage p ∧ ClosedFrobenius p :=
  isProperMap_iff_filtered_frobenius hp

example {X Y : TopCat.{u}} [QuasiSober X] [T0Space Y] (p : X ⟶ Y) :
    IsUniversallyClosed p ↔ FilteredClosedImage p ∧ ClosedFrobenius p :=
  isUniversallyClosed_iff_filtered_frobenius p

end

end TopologicalProperConverseExamples
