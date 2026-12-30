module

import HigherToposTheory

/-!
# Root-import public API check for `HigherToposTheory.Chapter6.LTopRepresentableSheaves`
-/

example : List Lean.Name :=
  [``HigherToposTheory.LTopRepresentableSheaves.isLocallySmallQuasicategory_LTop,
   ``HigherToposTheory.LTopRepresentableSheaves.IsCorepresentedBy,
   ``HigherToposTheory.LTopRepresentableSheaves.exists_isCorepresentedBy,
   ``HigherToposTheory.LTopRepresentableSheaves.IsCorepresentedBy.areHomotopic,
   ``HigherToposTheory.LTopRepresentableSheaves.IsCorepresentedBy.of_areHomotopic,
   ``HigherToposTheory.LTopRepresentableSheaves.IsCorepresentedBy.iff_areHomotopic,
   ``HigherToposTheory.LTopRepresentableSheaves.IsCorepresentedBy.nonempty_app_self,
   ``HigherToposTheory.LTopRepresentableSheaves.preservesSmallLimits_etaleSliceFunctor,
   ``HigherToposTheory.LTopRepresentableSheaves.IsCorepresentedBy.isLTopSheaf,
   ``HigherToposTheory.LTopRepresentableSheaves.IsRepresentableLTopSheaf,
   ``HigherToposTheory.LTopRepresentableSheaves.IsRepresentableLTopSheaf.isLTopSheaf,
   ``HigherToposTheory.LTopRepresentableSheaves.IsRepresentableLTopSheaf.mem_lTopSheaves,
   ``HigherToposTheory.LTopRepresentableSheaves.isRepresentableLTopSheaf_iff_of_areHomotopic,
   ``HigherToposTheory.LTopRepresentableSheaves.exists_isCorepresentedBy_of_isInfinityTopos]

/-- The definition of a corepresented functor is visible through the root import. -/
example (F : (HigherToposTheory.LTop.{0} : SSet.{2}) ⟶ HigherToposTheory.spaces.{1})
    (x : (HigherToposTheory.LTop.{0} : SSet.{2}).obj (Opposite.op (SimplexCategory.mk 0)))
    (h : HigherToposTheory.AreHomotopic
      (CategoryTheory.CategoryStruct.comp ((SSet.uliftFunctor.{3, 2}).map F)
        HigherToposTheory.spacesValueUniverseLift.{1})
      (HigherToposTheory.RepresentableToposSheaves.corepresentableFunctor
        (HigherToposTheory.LTop.{0} : SSet.{2}) x)) :
    HigherToposTheory.LTopRepresentableSheaves.IsCorepresentedBy F x := h
