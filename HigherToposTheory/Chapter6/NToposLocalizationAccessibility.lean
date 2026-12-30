module

public import HigherToposTheory.Chapter6.NTopoi

import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter5.PresheafSmallLimits
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all HigherToposTheory.Chapter6.LocalicPresheafCharacterization
import HigherToposTheory.Chapter6.NToposTopologicalLocalizations
import HigherToposTheory.Chapter6.PresentableNCategories
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.TopologicalLocalizationAccessibility
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Automatic accessibility of left exact localizations of truncated presheaves

[HTT Remark 6.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657) (April 9, 2017,
p. 639) combines Proposition 6.4.1.6 with Corollary 6.2.1.6. In the Book model the two results
apply at ambient universe `u + 1`, where `u` is the site universe. In any larger ambient
universe the fully faithful right adjoint identifies the target with the lift of a full
subcategory of the original truncated presheaves. The comparison preserves the given
localization endofunctor and the cardinal bound `Cardinal.{u}`.

`NegOneTopos` handles the extension to rank `-1` in HTT Remark 6.4.1.4.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (fullyFaithfulSSetULift isKappaFiltered_ulift_iff
  quasicategory_ulift_iff)

universe u v

namespace HigherToposTheory

open IndAmbient (isColimitDiagram_liftCone_iff)
open ColimitCompletion (exists_liftCone_eq)
open PresheafToposCotensors (exists_homotopyInverse)

set_option backward.isDefEq.respectTransparency false in
private theorem isSmallKappaContinuous_ambientLift {P : SSet.{u + 1}} [P.Quasicategory]
    {F : P ⟶ P} {κ : Cardinal.{u}} (hP : PresheafAmbient.AdmitsSmallColimits.{u} P)
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ) :
    IsSmallKappaContinuous.{max (u + 1) v, u, u} ((PresheafAmbient.ambientLift.{u, v}).map F) κ := by
  let U := PresheafAmbient.ambientLift.{u, v}
  let : (U.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  refine ⟨⟨inferInstance, hF.domain.isRegular, fun _ d ↦ hP.ulift d⟩,
    inferInstance, fun {K} hSmall hK c hc ↦ ?_⟩
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦
    Small.mk' ((equivShrink.{u} (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  obtain ⟨J, e, q, hq⟩ := exists_liftCone_eq c
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  have hJ : IsKappaFiltered J κ :=
    (isKappaFiltered_iff_shared J κ).2 ((isKappaFiltered_ulift_iff J κ).1
      ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ).2
        ((isKappaFiltered_iff_shared K κ).1 hK)))
  have hRestrict := (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc
  change IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫ c) at hRestrict
  rw [← hq] at hRestrict
  have hqF := hF.preserves_colimit hJ q ((isColimitDiagram_liftCone_iff q).1 hRestrict)
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (c ≫ U.map F)).2
  change IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫ c ≫ U.map F)
  rw [← Category.assoc, ← hq]
  simpa only [IndAmbient.liftCone, Functor.map_comp, Category.assoc] using
    (isColimitDiagram_liftCone_iff.{u + 1, v} (q ≫ F)).2 hqF

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 6.4.1.2.** A left exact localization of the `(n - 1)`-truncated presheaves
on a small ∞-category is accessible. The conclusion is the accessibility condition of
`IsNTopos` on the given pair of adjoints. -/
theorem exists_isKappaContinuousOfSize_truncatedPresheafLocalization
    (C : SSet.{u}) [C.Quasicategory] (n : ℕ) {X : SSet.{max (u + 1) v}}
    {L : (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X}
    {R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hLex : IsLeftExact L) :
    ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ R) κ := by
  let P := (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet
  let P₀ := (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, u + 1} C)).toSSet
  let U := PresheafAmbient.ambientLift.{u, v}
  let : P.Quasicategory := hLex.1
  let : X.Quasicategory := hLex.2.1
  have hP₀ : IsNTopos.{u, u + 1} n P₀ := isNTopos_truncatedPresheaves C n
  let : P₀.Quasicategory := hP₀.quasicategory
  let : (U.obj P₀).Quasicategory := (quasicategory_ulift_iff P₀).2 inferInstance
  let eP : U.obj P₀ ≅ P :=
    U.mapIso (truncatedObjectsIsoOfIso (presheavesAmbientSelfIso C) _) ≪≫
      truncatedObjectsUliftIso (printedPresheaves C) _
  let G : X ⟶ U.obj P₀ := R ≫ eP.inv
  have hG : SimplicialMap.IsFullyFaithful G := hR.comp
    (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _))
  -- Descend the full vertex image of the right adjoint to the original ambient universe.
  let prop : ObjectProperty P₀.HomotopyCategory := fun p ↦
    fullVertexImageObjects G (HomotopyCategory.mk (ULift.up (HomotopyCategory.objEquiv p)))
  let Y₀ := (fullSubcategory P₀ prop).toSSet
  let i : Y₀ ⟶ P₀ := (fullSubcategory P₀ prop).ι
  let : Y₀.Quasicategory := fullSubcategory_quasicategory _
  let : (U.obj Y₀).Quasicategory := (quasicategory_ulift_iff Y₀).2 inferInstance
  let eY : U.obj Y₀ ≅ (fullVertexImage G).toSSet :=
    uliftFullSubcategoryIso prop (fullVertexImageObjects G) (fun _ ↦ Iff.rfl)
  let e : X ⟶ U.obj Y₀ := toFullVertexImage G ≫ eY.inv
  have he : categoricalEquivalences e := categoricalEquivalences.comp_mem _ _
    ((isCategoricalEquivalence_toFullVertexImage_iff G).2 hG).categoricalEquivalences
    (categoricalEquivalences.of_isIso _)
  have heG : e ≫ U.map i = G := by
    change (toFullVertexImage G ≫ eY.inv) ≫ eY.hom ≫ (fullVertexImage G).ι = G
    rw [Category.assoc, Iso.inv_hom_id_assoc, toFullVertexImage_ι]
  obtain ⟨s, hes, hse⟩ := exists_homotopyInverse he
  let ff := fullyFaithfulSSetULift.{u + 1, v}
  let L₀ : P₀ ⟶ Y₀ := ff.preimage (eP.hom ≫ L ≫ e)
  have hL₀ : U.map L₀ = eP.hom ≫ L ≫ e := ff.map_preimage _
  have hRight : AreHomotopic (s ≫ G) (U.map i) := by
    simpa only [Category.assoc, heG, Category.id_comp] using hse.comp_right (U.map i)
  have hAdjU : IsQuasicategoryLeftAdjoint (U.map L₀) (U.map i) := by
    rw [hL₀]
    have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eP)
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj
        (isQuasicategoryLeftAdjoint_of_areHomotopic_id hes hse))
    apply IsQuasicategoryLeftAdjoint.of_areHomotopic_right h
    simpa only [G, Category.assoc] using hRight
  have hAdj₀ := isQuasicategoryLeftAdjoint_of_uliftFunctor_map_any hAdjU
  have hLex₀ : IsLeftExact L₀ := by
    rw [← isLeftExact_ulift_iff.{u + 1, v} L₀, hL₀]
    exact (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eP.hom)).comp
      (hLex.comp (isLeftExact_of_categoricalEquivalences he))
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι prop
  have hPresentable := hP₀.isPresentableQuasicategory
  obtain ⟨κ, _, _, hκ⟩ := IsPresentableQuasicategory.isAccessible_topologicalLocalization.{u, u}
    hPresentable hAdj₀ hi (hP₀.isTopologicalLocalization ⟨i, hAdj₀, hi⟩ hLex₀)
  have hκU := isSmallKappaContinuous_ambientLift.{u, v} hPresentable.2 hκ
  have hL₀i : U.map (L₀ ≫ i) = eP.hom ≫ L ≫ G := by
    rw [U.map_comp, hL₀]
    simp only [Category.assoc, heG]
  have hComp : AreHomotopic (eP.hom ≫ L ≫ R) (U.map (L₀ ≫ i) ≫ eP.hom) := by
    rw [hL₀i]
    simp only [G, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact AreHomotopic.refl _
  exact ⟨κ, ((isSmallKappaContinuous_iff_of_homotopic_equivalences
    (categoricalEquivalences.of_isIso eP.hom) (categoricalEquivalences.of_isIso eP.hom)
    hComp κ).1 hκU).toIsKappaContinuousOfSize⟩

/-- In the definition of an `n`-topos, the left exact localization of the truncated presheaves
can be specified by the adjunction, full faithfulness of the right adjoint, and left exactness. -/
theorem isNTopos_iff_exists_leftExactLocalization {n : ℕ} {X : SSet.{max (u + 1) v}} :
    IsNTopos.{u, v} n X ↔
      ∃ C : SSet.{u}, C.Quasicategory ∧
        ∃ (L : (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
          (R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet),
          IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L := by
  constructor
  · rintro ⟨C, hC, L, R, hAdj, hR, hLex, _⟩
    exact ⟨C, hC, L, R, hAdj, hR, hLex⟩
  · rintro ⟨C, hC, L, R, hAdj, hR, hLex⟩
    let : C.Quasicategory := hC
    exact ⟨C, hC, L, R, hAdj, hR, hLex,
      exists_isKappaContinuousOfSize_truncatedPresheafLocalization C n hAdj hR hLex⟩

end HigherToposTheory
