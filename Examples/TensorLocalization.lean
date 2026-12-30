module

import HigherToposTheory.Chapter3.EnrichedModel.TensorLocalization
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory

/-!
# Localizing `[1] ⊗ [1]` along the first factor

Let `C = D = [1]`, the simplicial walking arrow with objects `s` and `t`, and let `W` consist of
the arrow `s ⟶ t` of `C`. The family `W'` of HTT Lemma A.3.5.14 consists of the arrows
`(s, d) ⟶ (t, d)` of `[1] ⊗ [1]`. The canonical map `([1] ⊗ [1])[W'⁻¹] ⟶ [1][W⁻¹] ⊗ [1]`
restricts on `[1] ⊗ [1]` to the localization functor on the first factor, so it sends `(s, t)`
to `(s, t)`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace TensorLocalizationExamples

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

private abbrev V := SSet.{0}

private abbrev interval : EnrichedCat.{0,1,0} V := walkingArrow (𝟙_ V)

private abbrev s : interval := (WalkingArrow.Obj.source : WalkingArrow.Obj (𝟙_ V))

private abbrev t : interval := (WalkingArrow.Obj.target : WalkingArrow.Obj (𝟙_ V))

/-- The family `W` with the single member `s ⟶ t`. -/
private def ψ : PUnit.{1} → (walkingArrow (𝟙_ V) ⟶ interval) := fun _ ↦ 𝟙 interval

/-- The member of `W'` indexed by `(s ⟶ t, t)` is the arrow `(s, t) ⟶ (t, t)`. -/
example : (tensorFamily ψ interval (PUnit.unit, t)).obj WalkingArrow.Obj.source =
      (⟨s, t⟩ : EnrichedTensor interval interval) ∧
    (tensorFamily ψ interval (PUnit.unit, t)).obj WalkingArrow.Obj.target =
      (⟨t, t⟩ : EnrichedTensor interval interval) :=
  ⟨rfl, rfl⟩

/-- The canonical map sends the image of `(s, t)` to `(s, t)`, with `s` its image in the
localization `[1][W⁻¹]`. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ∀ {E : EnrichedCat.{0, 1, 0} V} (i : walkingArrow (𝟙_ V) ⟶ E),
      (tensorLocalizationMap i ψ interval).obj
          ((toEnrichedLocalization i (tensorFamily ψ interval)).obj
            (⟨s, t⟩ : EnrichedTensor interval interval)) =
        (⟨(toEnrichedLocalization i ψ).obj s, t⟩ :
          EnrichedTensor (enrichedLocalization i ψ) interval) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  intro E i
  exact congrArg (fun F : tensorObj interval interval ⟶ _ ↦ F.obj ⟨s, t⟩)
    (toEnrichedLocalization_tensorLocalizationMap i ψ interval)

end

end TensorLocalizationExamples
