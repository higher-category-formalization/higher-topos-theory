module

import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSliceIso

/-! Pointwise invertibility on the whole original completed chart. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification

universe u

noncomputable section
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

set_option maxHeartbeats 650000 in
private theorem pairedCompletedComparison_isIso
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)) :
    IsIso (natTransHom (pairedCompletedComparison J hX)) := by
  apply (natTransHom_isIso_iff _).2
  rintro ⟨i, x⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, spaces.ofKan Y = x := spaces.vertexEquiv.symm.surjective x
  have hi := (natTransHom_isIso_iff (pairedCompletedSlice J hX Y)).1
    (pairedCompletedSlice_isIso J hX I hIcof hIw dI Y) (ULift.up i)
  rw [pairedCompletedSlice, homEdge_homotopyPrecomp] at hi
  exact hi

end

end HigherToposTheory.HoyoisTestSpaceNaturality
