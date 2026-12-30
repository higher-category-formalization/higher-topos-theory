module

import HigherToposTheory.Chapter5.PresentableCorepresentability
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.FilteredCategoricalEquivalences
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Transport of fixed-smallness continuity
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private abbrev A := SSet.uliftFunctor.{w,u+1}

set_option backward.isDefEq.respectTransparency false in
private theorem preservesFilteredColimits_lift_iff
    {B D : SSet.{u+1}} [B.Quasicategory] [D.Quasicategory]
    (f : B ⟶ D) (κ : Cardinal.{u}) :
    PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} (A.{u,w}.map f) κ ↔
      PreservesSmallKappaFilteredColimits.{u+1,u,u} f κ := by
  refine ⟨?_, preservesSmallKappaFilteredColimits_lift⟩
  intro h K hSmall hK q hq
  have hLift : HigherToposTheory.IsKappaFiltered (A.{u,w}.obj K) κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K κ).2
        ((isKappaFiltered_iff_shared _ _).1 hK))
  have hCol := @h _ (IndAmbient.small_lift K) hLift (IndAmbient.liftCone.{u+1,w} q)
    ((IndAmbient.isColimitDiagram_liftCone_iff q).2 hq)
  apply (IndAmbient.isColimitDiagram_liftCone_iff.{u+1,w} (q ≫ f)).1
  simpa only [IndAmbient.liftCone, Functor.map_comp, Category.assoc] using hCol

private theorem preservesFilteredColimits_comp_equivalence_iff
    {B C D : SSet.{max (u+1) w}} [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {e : B ⟶ C} (he : categoricalEquivalences e) (f : C ⟶ D) (κ : Cardinal.{u}) :
    PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} (e ≫ f) κ ↔
      PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} f κ := by
  constructor
  · intro h K hSmall hK q hq
    obtain ⟨g, heg, hge⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, hge, heg⟩
    have hp := h hK (q ≫ g) ((isColimitDiagram_comp_iff_of_categoricalEquivalences hg q).2 hq)
    have hhom := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hge
    apply (isColimitDiagram_iff_of_areHomotopic (((hhom.comp_right f).comp_left q))).1
    exact (Category.assoc q g (e ≫ f)) ▸ hp
  · intro h K hSmall hK q hq
    exact (Category.assoc q e f) ▸ h hK (q ≫ e)
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq)

private theorem accessibleFunctor_of_adjacentModel_iff
    {B : SSet.{u+1}} [B.Quasicategory] (hB : IsPresentableQuasicategory.{u,u+1} B)
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    {e : A.{u,w}.obj B ⟶ C} (he : categoricalEquivalences e)
    {F : C ⟶ A.{u,w}.obj spaces.{u}} {G : B ⟶ spaces.{u}} (hG : A.{u,w}.map G = e ≫ F) :
    (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max (u+1) w,u,u} F κ) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u+1,u,u} G κ) := by
  let : (A.{u,w}.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (A.{u,w}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h (κ : Cardinal.{u}) :
      PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} F κ ↔
        PreservesSmallKappaFilteredColimits.{u+1,u,u} G κ :=
    (preservesFilteredColimits_comp_equivalence_iff he F κ).symm.trans
      (hG ▸ preservesFilteredColimits_lift_iff G κ)
  constructor
  · rintro ⟨κ, hκ⟩
    exact ⟨κ, ⟨⟨inferInstance, hκ.domain.isRegular, fun _ d ↦ hB.2 d⟩, inferInstance,
      (h κ).1 hκ.preserves_colimit⟩⟩
  · rintro ⟨κ, hκ⟩
    exact ⟨κ, ⟨⟨inferInstance, hκ.domain.isRegular, fun _ d ↦ hC.2 d⟩, inferInstance,
      (h κ).2 hκ.preserves_colimit⟩⟩

end
end HigherToposTheory.PresentableCorepresentability
