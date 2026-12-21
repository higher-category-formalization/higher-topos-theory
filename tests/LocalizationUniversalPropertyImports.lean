module

public import HigherToposTheory

/-! Downstream access to the inverting-functor full subcategory from the Book root. -/

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open scoped Simplicial

universe u

noncomputable example {C D K : SSet.{u}} (L : C ⟶ D) (F : C ⟶ K)
    (hF : InvertsLocalizationEdges L F) : (localizationInvertingFunctors L K : SSet.{u}) _⦋0⦌ := by
  refine ⟨functionSpaceVertexEquiv C K F, (mem_fullSubcategory_obj_zero _ _).2 ?_⟩
  change InvertsLocalizationEdges L ((functionSpaceVertexEquiv C K).symm
    (functionSpaceVertexEquiv C K F))
  simpa only [Equiv.symm_apply_apply] using hF

example {C D K : SSet.{u}} [K.Quasicategory] (L : C ⟶ D) :
    (localizationInvertingFunctors L K : SSet.{u}).Quasicategory :=
  inferInstance
