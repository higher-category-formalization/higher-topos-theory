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
open LeanFormalizations.Quasicategories.SimplicialComponents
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

example : Fibration forgetLabels ∧ ¬ IsFibrant target ∧
    ¬ Function.Injective forgetLabels.obj := by
  have hW : weakEquivalences SmallSimplicialCategory.{0} = bergnerWeakEquivalences :=
    isExcellentModelCategory_kan.enrichedModel_weakEquivalences.trans enrichedWeakEquivalences_kan
  let e := ((fullyFaithful_iff forgetLabels).2 fun _ _ ↦ by
    change Function.Bijective (mapπ₀ (𝟙 _))
    exact Function.bijective_iff_has_inverse.2 ⟨id, mapπ₀_id_apply, mapπ₀_id_apply⟩).some
  have hLocal : IsLocalFibration (homotopyBase SSet.{0}) forgetLabels := by
    refine (isLocalFibration_kan_iff forgetLabels).2 ⟨fun _ _ ↦ inferInstanceAs (Fibration (𝟙 _)), ?_⟩
    intro x y i
    let z : ObjectFirst.onLabels (Prod.fst : target × Bool → target) := (y, x.2)
    exact ⟨z, rfl, e.preimageIso (X := of x) (Y := of z) i,
      e.map_preimage (X := of x) (Y := of z) i.hom⟩
  exact ⟨(bergner_fibration_iff_isLocalFibration cofibrations_eq hW forgetLabels).2 hLocal,
    fun h ↦ not_kanComplex_stdSimplex_one
      ((bergner_isFibrant_iff_isLocallyFibrant cofibrations_eq hW target).1 h
        WalkingArrow.Obj.source WalkingArrow.Obj.target),
    fun h ↦ Bool.false_ne_true (congrArg Prod.snd (h
      (a₁ := (WalkingArrow.Obj.source, false)) (a₂ := (WalkingArrow.Obj.source, true)) rfl))⟩

end

end BergnerFibrationsExamples
