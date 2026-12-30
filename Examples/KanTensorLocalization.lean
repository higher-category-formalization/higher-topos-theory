module

import HigherToposTheory.Chapter4.KanTensorLocalization

/-!
# HTT Lemma A.3.5.14 for `[1] ⊗ [1]` over Kan complexes

Let `C = D = [1]`, the simplicial walking arrow, and let `W` consist of its nonidentity arrow.
Attach the walking arrow along the factorization of `[1] ⟶ [1]^≃` into a cofibration followed by
a trivial fibration. Then the canonical map `([1] ⊗ [1])[W'⁻¹] ⟶ [1][W⁻¹] ⊗ [1]` is a weak
equivalence of simplicial categories.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace KanTensorLocalizationExamples

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

private abbrev interval : SmallSimplicialCategory.{0} := walkingArrow (𝟙_ SSet.{0})

/-- The family `W` with the single member `[1] ⟶ [1]`. -/
private def ψ : PUnit.{1} → (walkingArrow (𝟙_ SSet.{0}) ⟶ interval) := fun _ ↦ 𝟙 interval

example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ∃ (E : SmallSimplicialCategory.{0}) (i : walkingArrow (𝟙_ SSet.{0}) ⟶ E)
      (e : E ⟶ walkingIsomorphism SSet.{0}), Cofibration i ∧ WeakEquivalence e ∧
      i ≫ e = walkingArrowToIsomorphism SSet.{0} ∧
      WeakEquivalence (tensorLocalizationMap i ψ interval) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  let h := factorizationData (cofibrations _) (trivialFibrations _)
    (walkingArrowToIsomorphism SSet.{0})
  have : Cofibration h.i := (cofibration_iff _).2 h.hi
  have : WeakEquivalence h.p := (weakEquivalence_iff _).2 h.hp.2
  exact ⟨h.Z, h.i, h.p, inferInstance, inferInstance, h.fac,
    weakEquivalence_tensorLocalizationMap_sSet h.i h.p h.fac ψ interval⟩

end

end KanTensorLocalizationExamples
