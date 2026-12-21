module

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import HigherToposTheory.Chapter5.IdempotentCompletionCofinality

/-!
The walking retraction gives a proper full inclusion on `X`. The coherent
retraction `Y ⟶ X ⟶ Y` gives density at the omitted vertex `Y`, where the
undercategory pullback in Theorem A is still weakly contractible.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.WalkingRetract
open scoped Simplicial

namespace IdempotentCompletionCofinalityExample

private abbrev P : ObjectProperty IdemPlus.{0}.HomotopyCategory :=
  fun c ↦ c = HomotopyCategory.mk (nerveVertex X)

private abbrev F := fullSubcategory IdemPlus.{0} P

private theorem retractDense (y : IdemPlus.{0} _⦋0⦌) :
    ∃ x : (F : SSet.{0}) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (F.ι.app (op ⦋0⦌) x))) := by
  let x : (F : SSet.{0}) _⦋0⦌ := ⟨nerveVertex X, (mem_fullSubcategory_obj_zero P _).2 rfl⟩
  obtain ⟨c, rfl⟩ := nerveVertex_surjective y
  cases c
  · exact ⟨x, ⟨Retract.mk (𝟙 _) (𝟙 _)⟩⟩
  · exact ⟨x, ⟨WeakRetractionDiagram.retractInHomotopyCategory Ret.{0}.ι⟩⟩

example : nerveVertex Y ∉ Set.range (F.ι.app (op ⦋0⦌)) ∧ IsCofinal F.ι ∧
    IsWeaklyContractible (pullback F.ι
      (simplicialUndercategoryProjection (SSet.const (nerveVertex Y) : Δ[0] ⟶ IdemPlus.{0}))) := by
  have hf := isFullyFaithful_fullSubcategory_ι P
  refine ⟨?_, isCofinal_of_fullyFaithful_of_retractDense F.ι hf retractDense,
    isWeaklyContractible_undercategoryPullback_of_fullyFaithful_of_retractDense
      F.ι hf retractDense (nerveVertex Y)⟩
  rintro ⟨a, ha⟩
  have h := (mem_fullSubcategory_obj_zero P _).1 a.property
  have hy : nerveVertex Y = (nerveVertex X : IdemPlus.{0} _⦋0⦌) :=
    ha.symm.trans (congrArg HomotopyCategory.objEquiv h)
  exact X_ne_Y (congrArg nerveEquiv hy).symm

end IdempotentCompletionCofinalityExample
