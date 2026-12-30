module

import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import all HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.FilteredCategoricalEquivalences
import HigherToposTheory.Chapter4.InfinityColimitComparison

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{w,u+1}

set_option backward.isDefEq.respectTransparency false in
private theorem admitsSmallColimits_of_lift_equivalence {B : SSet.{u+1}} [B.Quasicategory]
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {e : U.{u,w}.obj B ⟶ C}
    (he : categoricalEquivalences e) (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) :
    PresheafAmbient.AdmitsSmallColimits.{u} B := by
  let : (U.{u,w}.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  intro K hK d
  have hsmall : FunctorToTypes.Small.{u} (U.{u,w}.obj K) := IndAmbient.small_lift K
  let p := U.{u,w}.map d
  obtain ⟨c, hc, hcol⟩ := @hC _ hsmall (p ≫ e)
  let y := (simplicialUndercategoryVertexEquiv (p ≫ e)).symm ⟨c, hc⟩
  have hy : IsInfinityColimit (p ≫ e) y := by
    rw [isInfinityColimit_iff_isColimitDiagram, show y = (simplicialUndercategoryVertexEquiv
      (p ≫ e)).symm ⟨c, hc⟩ from rfl, Equiv.apply_symm_apply]
    exact hcol
  let f := simplicialUndercategoryPostcomp p e
  have hf : SimplicialMap.IsCategoricalEquivalence f :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he).simplicialUndercategoryPostcomp p
  let G := mapHomotopyCategory f
  let : G.IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  let x := HomotopyCategory.objEquiv (G.objPreimage (HomotopyCategory.mk y))
  have hx : HomotopyCategory.mk x = G.objPreimage (HomotopyCategory.mk y) :=
    HomotopyCategory.objEquiv.symm_apply_apply _
  let i : HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y :=
    eqToIso (congrArg G.obj hx) ≪≫ G.objObjPreimageIso (HomotopyCategory.mk y)
  have hx₀ := (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence hf x).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso i).2 (SimplicialMap.IsHInitial.of_isInitial hy))
  have hx₁ : IsInfinityColimit p x := (isInfinityColimit_iff_isHInitial p x).2 hx₀
  let a := simplicialUndercategoryVertexEquiv p x
  let q := IndAmbient.descendCone.{u+1,w} a.val
  have hq := IndAmbient.liftCone_descendCone a.val
  refine ⟨q, (fullyFaithfulSSetULift.{u+1,w}).map_injective ?_, ?_⟩
  · rw [← IndAmbient.liftCone_diagram, hq]
    exact a.property
  · exact (IndAmbient.isColimitDiagram_liftCone_iff q).1
      (hq.symm ▸ (isInfinityColimit_iff_isColimitDiagram p x).1 hx₁)

/-- The Ind diagram from the original accessibility witness supplies a
presentable model in the classifier's adjacent universe. -/
theorem exists_adjacent_presentable_model
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, max (u+1) w} C) :
    ∃ (B : SSet.{u+1}) (_ : B.Quasicategory) (e : U.{u,w}.obj B ⟶ C),
      categoricalEquivalences e ∧ IsPresentableQuasicategory.{u,u+1} B := by
  obtain ⟨⟨κ, hκ, A, hA, e, he⟩, hcol⟩ :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC
  let B := (indObjects A κ : SSet.{u+1})
  let : B.Quasicategory := inferInstanceAs (indObjects A κ : SSet.{u+1}).Quasicategory
  let i : (SSet.uliftFunctor.{u+1,u+1}).obj B ≅ B := uliftFunctorSelfIso B
  exact ⟨B, inferInstance, e, he,
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u+1} B).2
      ⟨⟨κ, hκ, A, hA, i.hom, categoricalEquivalences.of_isIso i.hom⟩,
        admitsSmallColimits_of_lift_equivalence he hcol⟩⟩

end
end HigherToposTheory.PresentableRepresentability
