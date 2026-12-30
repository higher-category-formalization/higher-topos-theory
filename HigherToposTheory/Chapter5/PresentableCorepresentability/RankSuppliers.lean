module

import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import all HigherToposTheory.Chapter5.SimpsonPresentability
import HigherToposTheory.Chapter5.AccessibilityRankRecognition
import HigherToposTheory.Chapter5.AccessibleFunctorSmallGeneration
import HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
import HigherToposTheory.Chapter5.PresentableSmallLimits

/-!
# Common compact generation ranks
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace PresentableCorepresentability

noncomputable section

private abbrev compactObject (C : SSet.{u+1}) (κ : Cardinal.{u}) :=
  IsKappaCompactObject.{u+1,u,u} (C := C) κ

private theorem hasSmallFilteredColimits {C : SSet.{u+1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u,u+1} C) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u+1,u,u} C κ :=
  ⟨inferInstance, hκ, fun _ d ↦ hC.2 d⟩

private theorem smallKappaCompactObjects_eq_presentableCompactSubcategory
    {C : SSet.{u+1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u,u+1} C)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    smallKappaCompactObjects.{u+1,u,u} C κ = presentableCompactSubcategory C κ := by
  apply congrArg (fullSubcategory C)
  funext x
  apply propext
  exact (and_iff_right (hasSmallFilteredColimits hC hκ)).symm.trans
    (isKappaCompactObject_iff κ (HomotopyCategory.objEquiv x)).symm

private theorem exists_commonRank {C : SSet.{u+1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u,u+1} C) {γ : Cardinal.{u}} (hγ : γ.IsRegular) :
    ∃ τ : Cardinal.{u}, γ < τ ∧ τ.IsRegular ∧
      HasSmallKappaFilteredColimits.{u+1,u,u} C τ ∧
      IsEssentiallySmallQuasicategory.{u} (presentableCompactSubcategory C τ).toSSet ∧
      HasCompactColimitPresentations C τ := by
  obtain ⟨κ, hκ, hacc⟩ := ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, 0} C).1 hC).1
  let μ := max κ γ
  have hμ : μ.IsRegular := by
    dsimp [μ]
    rcases le_total κ γ with h | h
    · simpa [max_eq_right h] using hγ
    · simpa [max_eq_left h] using hκ
  obtain ⟨τ, hτ, hlt, hs, _⟩ := FunctorAccessibility.exists_sharpCardinalForShape (Δ[0] : SSet.{u}) hμ
  have hsκ : HasSharpCardinalBound κ τ :=
    fun a ha b hb ↦ hs a ha b (hb.trans_le (le_max_left _ _))
  have hκτ : κ < τ := (le_max_left κ γ).trans_lt hlt
  have hγτ : γ < τ := (le_max_right κ γ).trans_lt hlt
  have ha := (isKappaAccessibleQuasicategoryInAmbient_iff (C := C)).1 hacc
  obtain ⟨_, hGen, B, hB, g, hg⟩ :=
    ha.sharpRank_compactModel_and_generates hκ hτ hκτ hsκ
  have hSmall : IsEssentiallySmallQuasicategory.{u}
      (smallKappaCompactObjects.{u+1,u,u} C τ).toSSet := by
    let U := SSet.uliftFunctor.{u+1,u}
    let : (U.obj B).Quasicategory := (quasicategory_ulift_iff _).2 hB
    refine ⟨U.obj B, fun d ↦ small_of_injective
      (ULift.down_injective : Function.Injective (ULift.down : ULift.{u+1} (B.obj d) → B.obj d)),
      inferInstance, g, hg⟩
  refine ⟨τ, hγτ, hτ, hasSmallFilteredColimits hC hτ, ?_, ?_⟩
  · rwa [← smallKappaCompactObjects_eq_presentableCompactSubcategory hC hτ]
  · intro x
    obtain ⟨K, hSmallK, d, c, hK, hc, hd, ht⟩ := hGen x
    refine ⟨K, hSmallK, hK, c, hc, ht, fun k ↦ ?_⟩
    rw [hd]
    have hck : IsSmallKappaCompact.{u+1,u,u}
        (SSet.const ((d.app (op ⦋0⦌) k).val)) τ :=
      (mem_fullSubcategory_obj_zero _ _).1 ((d.app (op ⦋0⦌) k).property)
    exact (isKappaCompactObject_iff τ _).2 ⟨hasSmallFilteredColimits hC hτ, hck⟩

private theorem exists_original_smallLimit {C : SSet.{u+1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u,u+1} C)
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (d : K ⟶ C) :
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q :=
  IsPresentableQuasicategory.exists_limitDiagram.{u, 0} hC d

end
end PresentableCorepresentability
end HigherToposTheory
