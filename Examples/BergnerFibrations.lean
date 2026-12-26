module

import HigherToposTheory.Chapter3.EnrichedModel.BergnerFibrations
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectFirstPresentation
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

/-!
# A Bergner fibration over a non-fibrant simplicial category

Duplicate both objects of the walking arrow on the standard simplicial interval. Forgetting the
extra label leaves every mapping simplicial set unchanged and identifies distinct source objects.
-/

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.JoyalBergner
open scoped Simplicial

namespace BergnerFibrationsExamples

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory isMonoidal_weakEquivalences_kan
  preservesColimits_tensorLeft_sset preservesColimits_tensorRight_sset

local instance : ModelCategory SmallSimplicialCategory.{0} :=
  isExcellentModelCategory_kan.{0}.enrichedModel

private abbrev target : SmallSimplicialCategory.{0} := walkingArrow (Δ[1] : SSet.{0})

private abbrev forgetLabels := ObjectFirst.reindexComparison (Prod.fst : target × Bool → target)

private theorem cofibrations_eq :
    cofibrations SmallSimplicialCategory.{0} = weakSaturation.{0} bergnerGenerators := by
  let := isLocallyPresentable_smallSimplicialCategory.{0}
  rw [isExcellentModelCategory_kan.enrichedModel_cofibrations, enrichedCofibrations_kan,
    weakSaturation_eq_llp_rlp_of_isLocallyPresentable]

example : IsLocalFibration (homotopyBase SSet.{0}) forgetLabels ∧
    ¬ IsFibrant target ∧ ¬ Function.Injective forgetLabels.obj := by
  have hW : weakEquivalences SmallSimplicialCategory.{0} = bergnerWeakEquivalences :=
    isExcellentModelCategory_kan.enrichedModel_weakEquivalences.trans enrichedWeakEquivalences_kan
  have ht : trivialFibrations SmallSimplicialCategory.{0} forgetLabels := by
    rw [trivialFibrations_eq_generating_rlp cofibrations_eq]
    refine (bergnerGenerators_rlp_iff forgetLabels).2 ⟨fun x ↦ ⟨(x, false), rfl⟩, ?_⟩
    intro x y
    change (monomorphisms SSet.{0}).rlp (𝟙 _)
    exact (monomorphisms SSet.{0}).rlp.id_mem _
  let : Fibration forgetLabels := ((mem_trivialFibrations_iff _).1 ht).1
  exact ⟨isLocalFibration_of_bergner_fibration cofibrations_eq hW forgetLabels,
    fun h ↦ not_kanComplex_stdSimplex_one
      ((isLocallyFibrant_of_bergner_isFibrant cofibrations_eq hW target)
        WalkingArrow.Obj.source WalkingArrow.Obj.target),
    fun h ↦ Bool.false_ne_true (congrArg Prod.snd (h
      (a₁ := (WalkingArrow.Obj.source, false)) (a₂ := (WalkingArrow.Obj.source, true)) rfl))⟩

end

end BergnerFibrationsExamples
