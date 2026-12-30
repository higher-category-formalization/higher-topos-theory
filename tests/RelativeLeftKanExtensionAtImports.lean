module

import HigherToposTheory.Chapter4.RelativeLeftKanExtensionAt

/-! The narrow module suffices to apply Remark 4.3.2.3 at every object at once. When the full
subcategory contains all objects, every functor is a `p`-left Kan extension of its restriction. -/

open CategoryTheory HigherToposTheory
open HigherToposTheory.PointwiseKanExtension

universe u

example {B D E : SSet.{u}} [B.Quasicategory] [E.Quasicategory] (p : D ⟶ E)
    [SSet.InnerFibration p] (F : B ⟶ D) :
    IsPointwiseRelativeLeftKanExtension (⊤ : ObjectProperty B.HomotopyCategory)
      ((fullSubcategory B ⊤).ι ≫ F) p (F ≫ p) F :=
  (isPointwiseRelativeLeftKanExtension_iff_forall rfl rfl).2 fun x ↦
    isRelativeLeftKanExtensionAt_of_mem p F ((mem_fullSubcategory_obj_zero ⊤ x).2 trivial)

example : List Lean.Name :=
  [ ``isRelativeLeftKanExtensionAt_iff
  , ``isRelativeLeftKanExtensionAt_stdSimplexZero_iff
  , ``isPointwiseRelativeLeftKanExtension_stdSimplexZero_iff ]
