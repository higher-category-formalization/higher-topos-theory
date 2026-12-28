module

import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedHomSlice
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSourceFamily
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedHomIso
import all HigherToposTheory.Chapter7.HypercoverFixedConstantHomEquivalence
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport

/-! Invertibility of the actual completed Hom comparison on each original test slice. -/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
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

private abbrev pairedCompletedSlice (Y : KanCat.{u}) :=
  homotopyPrecomp (strictSlice J (X := X) Y) (pairedCompletedComparison J hX)

private theorem pairedCompletedSlice_isIso
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
    (Y : KanCat.{u}) :
    IsIso (natTransHom (pairedCompletedSlice J hX Y)) := by
  let Q := HoyoisLocalizedComparison.constantCoefficient (C := C) Y.obj
  let H := fixedCompletedPresheafHomComparison C J X Q
  let := fixedCompletedHomMap_isIso_constant I hIcof hIw dI J X Y
  have h := fixedCompletedComparison_isIso J (X := X) (P := Q)
  refine (natTransHom_isIso_iff _).2 fun k ↦ ?_
  obtain ⟨i, rfl⟩ := ULift.up_surjective k
  have hi : IsIso (homMk (homEdge H (ULift.up i))) := (natTransHom_isIso_iff H).1 h _
  rw [pairedCompletedSlice, homEdge_homotopyPrecomp]
  exact isIso_homMk_of_edge_eq _ _ (pairedCompletedComparison_edge_at J hX i Y).symm hi

end

end HigherToposTheory.HoyoisTestSpaceNaturality
