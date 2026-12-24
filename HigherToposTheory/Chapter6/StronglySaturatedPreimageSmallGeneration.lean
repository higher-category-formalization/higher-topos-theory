module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter6.InvertedArrowsSmallGeneration
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.SaturatedFactorizationSystems
import all HigherToposTheory.Chapter6.CompactlyFactorizableClasses
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion

/-!
# Preimages of strongly saturated classes of small generation

We prove HTT Proposition 5.5.4.16: if `f : C ⟶ D` is a colimit-preserving functor between
presentable quasicategories and `S` is a strongly saturated class of arrows of `D` of small
generation, then `f⁻¹ S` is of small generation.

A small generating set of `S` gives a localization functor `L : D ⟶ D` which inverts exactly the
arrows in `S` and commutes with small `κ`-filtered colimits for some `κ`. So `f⁻¹ S` consists of the
arrows inverted by `f ≫ L`, and
`isSmallGeneratedStronglySaturated_of_mem_iff_isEquivalenceEdge_comp` applies. The printed proof
first replaces `D` by the `S`-local objects and then writes the category of arrows in `f⁻¹ S` as a
homotopy fiber product of presentable quasicategories; no such fiber product is used here.

Presentable means accessible with small colimits. Accessibility is the compact generation form
`IsAccessibleQuasicategory` of HTT Proposition 5.4.2.2 (3).

## Main result

* `IsSmallGeneratedStronglySaturated.preimage`: HTT Proposition 5.5.4.16.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

open LocalEquivalences PresheafAmbient CompactlyFactorizable

/-! ### Local objects of a strongly saturated class of small generation -/

section Local

variable {D : SSet.{u}} [D.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ D)}

/-- Locality is invariant under equivalence of objects. -/
theorem isLocal_of_iso {z z' : D _⦋0⦌}
    (i : HomotopyCategory.mk z ≅ HomotopyCategory.mk z') (hz : IsLocal S z) : IsLocal S z' := by
  intro f hf
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have : IsIso (eEdge g) := (isIso_eEdge_iff g).2 (hg ▸ i.isIso_hom)
  let e := edgeOfSimplicialMap f
  have := (representedEdge_iff z f e rfl).1 (hz f hf)
  refine (representedEdge_iff z' f e rfl).2 ?_
  have h₀ := isIso_postHom (eVertex D (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (eEdge g)
  have h₁ := isIso_postHom (eVertex D (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) (eEdge g)
  have h := eHom_whisker_exchange SimplicialGeometricHomotopyCategory (eEdge e) (eEdge g)
  have h₂ := IsIso.comp_isIso' this h₀
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h₁ (h ▸ h₂) h

/-- If every object maps by an arrow in `S` to an object local for `S`, then every
`S`-equivalence lies in `S`. -/
theorem mem_of_isLocalEquivalence (hD : AdmitsSmallColimits.{w, u} D)
    (hS : IsStronglySaturated.{u, w} S)
    (hloc : ∀ x : D _⦋0⦌, ∃ (y : D _⦋0⦌) (e : D.Edge x y),
      SSet.yonedaEquiv.symm e.edge ∈ S ∧ IsLocal S y)
    {f : (Δ[1] : SSet.{u}) ⟶ D} (hf : IsLocalEquivalence S f) : f ∈ S := by
  have hinit : HasInitialObject D := hasInitialObject_of_admitsSmallColimits hD
  have hV : IsStronglySaturated.{u, w} {f | IsLocalEquivalence S f} :=
    isStronglySaturated_isLocalEquivalence (fun _ _ p ↦ hD p) S
  have hSV {f} (hf : f ∈ S) : IsLocalEquivalence S f := fun z hz ↦ hz f hf
  obtain ⟨x, x', g, rfl⟩ : ∃ (x x' : D _⦋0⦌) (g : D.Edge x x'), SSet.yonedaEquiv.symm g.edge = f :=
    ⟨_, _, edgeOfSimplicialMap f, Equiv.symm_apply_apply _ _⟩
  obtain ⟨y, e, he, hy⟩ := hloc x
  obtain ⟨y', e', he', hy'⟩ := hloc x'
  -- Maps to a local object extend along local equivalences.
  have ext {a b z : D _⦋0⦌} (hz : IsLocal S z) (l : D.Edge a b)
      (hl : IsLocalEquivalence S (SSet.yonedaEquiv.symm l.edge))
      (v : HomotopyCategory.mk a ⟶ HomotopyCategory.mk z) : ∃ w, homMk l ≫ homMk w = v := by
    obtain ⟨w, hw⟩ := exists_homMk_comp_eq l
      ((isIso_nativePrecomposition_iff_representedEdge z _).2 (hl z hz)) v
    obtain ⟨w', rfl⟩ := exists_edge_of_homotopyCategory_hom w
    exact ⟨w', hw⟩
  obtain ⟨h, hh⟩ := ext hy' e (hSV he) (homMk g ≫ homMk e')
  have hhV := (mem_iff_of_square hV (hSV he) (hSV he') hh).1 hf
  have hid (z : D _⦋0⦌) : IsLocalEquivalence S (SSet.yonedaEquiv.symm (Edge.id z).edge) :=
    hV.mem_of_isEquivalenceEdge hinit ((isEquivalenceEdge_symm_iff _).2 (by
      rw [HomotopyCategory.homMk_id]; infer_instance))
  obtain ⟨k, hk⟩ := ext hy h hhV (𝟙 _)
  have hkV := (mem_iff_of_square hV (e := Edge.id y) (e' := k) (α := h) (β := Edge.id y) hhV (hid y)
    (by rw [hk, HomotopyCategory.homMk_id, Category.comp_id])).1 (hid y)
  obtain ⟨l, hl⟩ := ext hy' k hkV (𝟙 _)
  have hiso : IsIso (homMk h) := by
    have hhl : homMk h = homMk l := by
      rw [← Category.comp_id (homMk h), ← hl, ← Category.assoc, hk, Category.id_comp]
    exact ⟨homMk k, hk, by rw [hhl, hl]⟩
  exact (mem_iff_of_square hS he he' hh).2
    (hS.mem_of_isEquivalenceEdge hinit ((isEquivalenceEdge_symm_iff h).2 hiso))

end Local

/-- The property of being local for `S`. -/
private abbrev localProperty {D : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ D)) :
    ObjectProperty D.HomotopyCategory :=
  fun z ↦ IsLocal S (HomotopyCategory.objEquiv z)

section Reflection

variable {D : SSet.{u + 1}} [D.Quasicategory] {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ D)}

/-- Locality for a small set of generators is locality for the class. -/
private theorem isLocal_of_isLocal_generators (hD : AdmitsSmallColimits.{u, u + 1} D)
    {T : Set ((Δ[1] : SSet.{u + 1}) ⟶ D)} (hT : stronglySaturatedClosure.{u + 1, u} T = S)
    {z : D _⦋0⦌} (hz : IsLocal T z) : IsLocal S z := by
  rw [isLocal_iff_nativePrecomposition] at hz ⊢
  rw [← hT]
  exact (stronglySaturatedClosure_subset_iff
    (SaturatedFactorization.isStronglySaturated_isIso_nativePrecomposition hD z)).2 hz

private theorem exists_edge_mem_isLocal_of_isSmallGenerated
    (hD : IsPresentableQuasicategory.{u, u + 1} D) (hS : IsStronglySaturated.{u + 1, u} S)
    (hS' : IsSmallGeneratedStronglySaturated.{u + 1, u} S) (x : D _⦋0⦌) :
    ∃ (y : D _⦋0⦌) (e : D.Edge x y), SSet.yonedaEquiv.symm e.edge ∈ S ∧ IsLocal S y := by
  obtain ⟨T, _, hTS, hT⟩ := hS'
  obtain ⟨y, e, he, hy⟩ := IsPresentableQuasicategory.exists_edge_mem_isLocal.{u + 1, u} hD
    (isSmallGeneratedSaturated_saturatedClosure T) x
  exact ⟨y, e, (saturatedClosure_subset_iff (hS.isSaturated
    (hasInitialObject_of_admitsSmallColimits hD.2))).2 hTS he,
    isLocal_of_isLocal_generators hD.2 hT fun f hf ↦ hy f (subset_saturatedClosure T hf)⟩

/-- An edge in `S` with a target local for `S` is a localization morphism. -/
private theorem isLocalizationMorphism_of_mem_of_isLocal {x y : D _⦋0⦌}
    (e : D.Edge x y) (he : SSet.yonedaEquiv.symm e.edge ∈ S) (hy : IsLocal S y) :
    IsLocalizationMorphism (localProperty S) (SSet.yonedaEquiv.symm e.edge) := by
  refine (isLocalizationMorphism_iff _ _).2 ⟨?_, fun z hz ↦ ?_⟩
  · rw [edgeMap_target e]
    exact hy
  · exact (isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z _).1
      ((isLocal_iff_nativePrecomposition S z).1 hz _ he)

/-- The local objects of a strongly saturated class of small generation form a reflective
subcategory. -/
private theorem isReflectiveSubcategory_localProperty (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (hS : IsStronglySaturated.{u + 1, u} S)
    (hS' : IsSmallGeneratedStronglySaturated.{u + 1, u} S) :
    ∃ L : D ⟶ (fullSubcategory D (localProperty S) : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory D (localProperty S)).ι := by
  refine isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism _ fun x ↦ ?_
  obtain ⟨y, e, he, hy⟩ := exists_edge_mem_isLocal_of_isSmallGenerated hD hS hS' x
  exact ⟨SSet.yonedaEquiv.symm e.edge, edgeMap_source e,
    isLocalizationMorphism_of_mem_of_isLocal e he hy⟩

/-- Every reflector onto the local objects of a strongly saturated class `S` of small generation
commutes with small `κ`-filtered colimits for some `κ`, as an endofunctor of `D`, and inverts
exactly the arrows in `S`. -/
private theorem isKappaContinuousOfSize_and_mem_iff_of_reflector
    (hD : IsPresentableQuasicategory.{u, u + 1} D) (hS : IsStronglySaturated.{u + 1, u} S)
    (hS' : IsSmallGeneratedStronglySaturated.{u + 1, u} S)
    {L₀ : D ⟶ (fullSubcategory D (localProperty S) : SSet.{u + 1})}
    (hL₀ : IsQuasicategoryLeftAdjoint L₀ (fullSubcategory D (localProperty S)).ι) :
    (∃ κ : Cardinal.{u},
      IsKappaContinuousOfSize (L₀ ≫ (fullSubcategory D (localProperty S)).ι) κ) ∧
        ∀ m, m ∈ S ↔ m ∈ invertedArrows (L₀ ≫ (fullSubcategory D (localProperty S)).ι) := by
  have hloc := exists_edge_mem_isLocal_of_isSmallGenerated hD hS hS'
  obtain ⟨T, _, hTS, hT⟩ := hS'
  let P := localProperty S
  have hPq : (fullSubcategory D P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let L := L₀ ≫ (fullSubcategory D P).ι
  have hff := isFullyFaithful_fullSubcategory_ι P
  have hL : IsLocalizationEndofunctor L :=
    ⟨_, hPq, L₀, (fullSubcategory D P).ι, hL₀, hff, NaturallyEquivalent.refl _⟩
  -- The local objects are the objects of the essential image.
  have himg (z : D _⦋0⦌) : IsLocal (invertedArrows L) z ↔ IsLocal S z := by
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL₀
    rw [hL.isLocal_invertedArrows_iff, essentialImageProperty_comp_eq_of_adjoint hff η hη]
    constructor
    · rintro ⟨w, ⟨i⟩⟩
      obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
      exact isLocal_of_iso i ((mem_fullSubcategory_obj_zero P _).1 w.2)
    · exact fun hz ↦ ⟨HomotopyCategory.mk ⟨z, (mem_fullSubcategory_obj_zero P z).2 hz⟩,
        ⟨Iso.refl _⟩⟩
  have hSL (m) : m ∈ S ↔ m ∈ invertedArrows L := by
    rw [← hL.isLocalEquivalence_invertedArrows_iff]
    refine Iff.trans ⟨fun hm z hz ↦ hz m hm, mem_of_isLocalEquivalence hD.2 hS hloc⟩ ?_
    exact forall_congr' fun z ↦ by rw [himg]
  exact ⟨(hL.exists_isKappaContinuousOfSize_iff hD.1).2 ⟨T, fun m hm ↦ (hSL m).1 (hTS hm),
    inferInstance, fun z hz ↦ (himg z).2 (isLocal_of_isLocal_generators hD.2 hT hz)⟩, hSL⟩

end Reflection

/-! ### The main theorem -/

/-- **HTT Proposition 5.5.4.16.** Let `f : C ⟶ D` be a colimit-preserving functor between
presentable quasicategories and let `S` be a strongly saturated class of arrows of `D` of small
generation. Then the class `f⁻¹ S` of the arrows of `C` which `f` maps into `S` is of small
generation as a strongly saturated class. Strong saturation of `S` and of `f⁻¹ S` is part of
`IsSmallGeneratedStronglySaturated`. -/
theorem IsSmallGeneratedStronglySaturated.preimage {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsPresentableQuasicategory.{u, u + 1} D) {f : C ⟶ D}
    (hf : PreservesSmallColimits.{u} f) {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ D)}
    (hS : IsSmallGeneratedStronglySaturated.{u + 1, u} S) :
    IsSmallGeneratedStronglySaturated.{u + 1, u} ((· ≫ f) ⁻¹' S) := by
  have hS' : IsStronglySaturated.{u + 1, u} S := by
    obtain ⟨T, -, -, rfl⟩ := hS
    exact isStronglySaturated_stronglySaturatedClosure T
  obtain ⟨L₀, hL₀⟩ := isReflectiveSubcategory_localProperty hD hS' hS
  obtain ⟨⟨κ, hκ⟩, hL⟩ := isKappaContinuousOfSize_and_mem_iff_of_reflector hD hS' hS hL₀
  let L := L₀ ≫ (fullSubcategory D (localProperty S)).ι
  refine isSmallGeneratedStronglySaturated_of_mem_iff_isEquivalenceEdge_comp hC hD.1 (G := f ≫ L)
    ⟨κ, inferInstance, inferInstance, hκ.isRegular, fun {_} _ _ p ↦ hC.2 p,
      fun {K} _ hK c hc ↦ ?_⟩ (fun m ↦ ?_) (hS'.preimage f hC.2 hD.2 hf)
  · have h := hκ.preserves_colimit hK _ (hf c hc)
    exact h
  · rw [Set.mem_preimage, hL, ← Category.assoc]
    exact (isIso_homMk_iff_nonempty_invStruct _).symm

end

end HigherToposTheory
