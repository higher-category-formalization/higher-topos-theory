import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.IdempotentCompletionInitial

/-!
In the walking retraction, the initial vertex `Y` is outside the full
subcategory on `X`. The diagram `Y ⟶ X ⟶ Y` supplies the retraction at
that missing vertex.
-/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.WalkingRetract
open scoped Simplicial

noncomputable section

namespace IdempotentCompletionInitialExample

private abbrev P : ObjectProperty IdemPlus.{0}.HomotopyCategory :=
  fun c ↦ c = HomotopyCategory.mk (nerveVertex X)

private abbrev F := fullSubcategory IdemPlus.{0} P

private def x : (F : SSet.{0}) _⦋0⦌ :=
  ⟨nerveVertex X, (mem_fullSubcategory_obj_zero P _).2 rfl⟩

private theorem y_not_in_image :
    nerveVertex Y ∉ Set.range (F.ι.app (op ⦋0⦌)) := by
  rintro ⟨a, ha⟩
  have h := (mem_fullSubcategory_obj_zero P _).1 a.property
  have h' : nerveVertex Y = (nerveVertex X : IdemPlus.{0} _⦋0⦌) :=
    ha.symm.trans (congrArg HomotopyCategory.objEquiv h)
  exact X_ne_Y (congrArg nerveEquiv h').symm

private theorem retractDense (y : IdemPlus.{0} _⦋0⦌) :
    ∃ a : (F : SSet.{0}) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (F.ι.app (op ⦋0⦌) a))) := by
  obtain ⟨c, rfl⟩ := nerveVertex_surjective y
  cases c
  · exact ⟨x, ⟨WeakRetractionDiagram.retractInHomotopyCategory (SSet.const (nerveVertex X))⟩⟩
  · exact ⟨x, ⟨WeakRetractionDiagram.retractInHomotopyCategory Ret.{0}.ι⟩⟩

example : nerveVertex Y ∉ Set.range (F.ι.app (op ⦋0⦌)) ∧
    IsWeaklyContractible (F : SSet.{0}) :=
  ⟨y_not_in_image,
    isWeaklyContractible_of_fullyFaithful_of_retractDense F.ι
      (isFullyFaithful_fullSubcategory_ι P) retractDense
      ((isInitial_nerve_iff_nonempty_isInitial Y).2 ⟨isInitialY⟩)⟩

end IdempotentCompletionInitialExample
