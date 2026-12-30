module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactnessBridge
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.CompactPresheaves
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

open IndAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false


private theorem exists_fixedRank_reflector
    {A : SSet.{u}} [A.Quasicategory] {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {f : ambientInd.{u,v,w} A κ ⟶ X}
    (hf : categoricalEquivalences f) (hX : PresheafAmbient.AdmitsSmallColimits.{u} X) :
    ∃ (L : PresheafAmbient.presheaves.{u,w} A ⟶ X) (G : X ⟶ PresheafAmbient.presheaves.{u,w} A),
      IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        PreservesSmallKappaFilteredColimits.{max (u + 1) w,v,u} G κ := by
  let B := ambientInd.{u,v,w} A κ
  let Q := ambientIndFull.{u,v,w} A κ
  let e := ambientIndFullIso.{u,v,w} A κ
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (Q : SSet.{max (u + 1) w}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨g, hg, hfg, hgf⟩ := categoricalEquivalences.exists_inverse_adjunctions hf
  have hLoc : IsLocalizationFunctor g := ⟨f, hgf, categoricalEquivalences.fullyFaithful hf⟩
  have hB : PresheafAmbient.AdmitsSmallColimits.{u} B :=
    fun d ↦ hLoc.hasColimitsOfShape (fun p ↦ hX p) d
  have hDensity : HasIndDensityColimits.{u,v,w} A hκ := fun y ↦ by
    let : FunctorToTypes.Small.{u} (PresheafAmbient.densityIndex.{u,w} A y) :=
      PresheafAmbient.densityIndex_small A y
    exact hB (ambientIndDensityDiagram A hκ y)
  obtain ⟨l, hl⟩ := exists_reflector_of_ind_density A hκ hDensity
  have hE : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    adjunction_of_equivalence_and_inverse (categoricalEquivalences.fullyFaithful
      (categoricalEquivalences.of_isIso e.hom))
      (by rw [Iso.inv_hom_id]; exact AreHomotopic.refl _)
  let L := (l ≫ e.inv) ≫ f
  let G := (g ≫ e.hom) ≫ Q.ι
  refine ⟨L, G,
    isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ hl hE) hfg, ?_, ?_⟩
  · change SimplicialMap.IsFullyFaithful ((g ≫ e.hom) ≫ Q.ι)
    rw [Category.assoc]
    exact SimplicialMap.IsFullyFaithful.comp_of_quasicategories (categoricalEquivalences.fullyFaithful hg)
      (SimplicialMap.IsFullyFaithful.comp_of_quasicategories (categoricalEquivalences.fullyFaithful
        (categoricalEquivalences.of_isIso e.hom)) (isFullyFaithful_fullSubcategory_ι _))
  · intro K hKsmall hK c hc
    change IsColimitDiagram (c ≫ (g ≫ e.hom) ≫ Q.ι)
    rw [Category.assoc g, ambientIndFullIso_inclusion, ← Category.assoc]
    exact preservesSmallKappaFilteredColimits_lift
      (f := (indObjects A κ).ι) isColimitDiagram_indObjects_inclusion hK
      (c ≫ g) ((isColimitDiagram_comp_iff_of_categoricalEquivalences hg c).2 hc)

private theorem ambientYoneda_compact_at_rank {A : SSet.{u}}
    (x : (ambientSource.{u,w} A) _⦋0⦌) (κ : Cardinal.{v}) :
    IsSmallKappaCompact.{max (u + 1) w,v,u}
      (SSet.const ((PresheafAmbient.yoneda.{u,w} A).app (op ⦋0⦌) x)) κ := by
  obtain ⟨a, rfl⟩ := ULift.up_surjective x
  obtain ⟨x, rfl⟩ := ULift.up_surjective a
  apply (isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).2
  apply (IndAmbient.isKappaCompactVertex_lift_iff κ _).2
  exact (isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).1
    (isSmallKappaCompact_printedYonedaVertex x κ)

end
end HigherToposTheory.RelativeCompactCartesianPushout
