module

import HigherToposTheory.Chapter5.AccessibleSubcategoryNonRepleteRefutation
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Concrete non-replete counterexample witness for HTT Proposition 5.4.7.10 (Hub #3700)

At `u = 0`, `NonRepleteIntersectionCounterexample.DuplicatedSet.{0}` exhibits two literally
accessible full subcategories of an accessible ∞-category (`nonRepleteFamily true` and
`nonRepleteFamily false`), neither closed under isomorphism (witnessed by
`⟨PUnit, true⟩ ≅ ⟨PUnit, false⟩`), whose intersection contains `⟨Bool, true⟩`, omits
`⟨PUnit, true⟩`, and is not accessible as a subcategory.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.AccessibleSubcategoryNonRepleteRefutation

noncomputable section

/-- **Counterexample witness (Hub #3700).**
In `nerve DuplicatedSet.{0}`, both `nonRepleteFamily true` and `nonRepleteFamily false` are
literally accessible subcategories, neither is closed under isomorphisms (witnessed by
`⟨PUnit, true⟩ ≅ ⟨PUnit, false⟩`), their intersection contains `⟨Bool, true⟩` and omits
`⟨PUnit, true⟩`, and the intersection is not accessible as a subcategory. -/
theorem example_nonReplete_counterexample :
    let D := NonRepleteIntersectionCounterexample.DuplicatedSet.{0}
    let C := nerve D
    let vUnitT : C _⦋0⦌ := ComposableArrows.mk₀ ⟨PUnit, true⟩
    let vUnitF : C _⦋0⦌ := ComposableArrows.mk₀ ⟨PUnit, false⟩
    let vBoolT : C _⦋0⦌ := ComposableArrows.mk₀ ⟨Bool, true⟩
    IsIndAccessible.{0} C ∧
    (∀ b, IsIndAccessibleSubcategory.{0} C (NonRepleteIntersectionCounterexample.nonRepleteFamily.{0} b)) ∧
    Nonempty (HomotopyCategory.mk vUnitT ≅ HomotopyCategory.mk vUnitF) ∧
    NonRepleteIntersectionCounterexample.nonRepleteFamily.{0} true (HomotopyCategory.mk vUnitT) ∧
    ¬ NonRepleteIntersectionCounterexample.nonRepleteFamily.{0} true (HomotopyCategory.mk vUnitF) ∧
    NonRepleteIntersectionCounterexample.nonRepleteFamily.{0} false (HomotopyCategory.mk vUnitF) ∧
    ¬ NonRepleteIntersectionCounterexample.nonRepleteFamily.{0} false (HomotopyCategory.mk vUnitT) ∧
    vBoolT ∈ (intersectionSubcategory NonRepleteIntersectionCounterexample.nonRepleteFamily.{0}).obj (op ⦋0⦌) ∧
    vUnitT ∉ (intersectionSubcategory NonRepleteIntersectionCounterexample.nonRepleteFamily.{0}).obj (op ⦋0⦌) ∧
    ¬ IsIndAccessibleSubcategory.{0} C
      (fun x ↦ ∀ b, NonRepleteIntersectionCounterexample.nonRepleteFamily.{0} b x) := by
  intro D C vUnitT vUnitF vBoolT
  refine ⟨NonRepleteIntersectionCounterexample.isIndAccessible_nerve_duplicatedSet.{0},
    NonRepleteIntersectionCounterexample.isIndAccessibleSubcategory_nonRepleteFamily.{0},
    ?_, rfl, fun h ↦ Bool.noConfusion h, Or.inl rfl, ?_, ?_, ?_,
    NonRepleteIntersectionCounterexample.not_isIndAccessibleSubcategory_nonRepleteFamily_iInter.{0}⟩
  · have hIso : (⟨PUnit, true⟩ : D) ≅ ⟨PUnit, false⟩ :=
      { hom := ULift.up id, inv := ULift.up id, hom_inv_id := rfl, inv_hom_id := rfl }
    exact ⟨(homotopyCategoryNerveEquivalence D).fullyFaithfulFunctor.preimageIso
      (eqToIso (homotopyCategoryNerveEquivalence_functor_obj vUnitT) ≪≫ hIso ≪≫
        (eqToIso (homotopyCategoryNerveEquivalence_functor_obj vUnitF)).symm)⟩
  · rintro (hFalse | hNotSub)
    · exact Bool.noConfusion hFalse
    · exact hNotSub (inferInstanceAs (Subsingleton PUnit))
  · rw [mem_fullSubcategory_obj_zero]
    intro b
    cases b with
    | true => rfl
    | false =>
      exact Or.inr fun hSub ↦ Bool.noConfusion (hSub.elim true false)
  · rw [mem_fullSubcategory_obj_zero]
    intro hAll
    rcases hAll false with hFalse | hNotSub
    · exact Bool.noConfusion hFalse
    · exact hNotSub (inferInstanceAs (Subsingleton PUnit))

end

end HigherToposTheory.Examples.AccessibleSubcategoryNonRepleteRefutation
