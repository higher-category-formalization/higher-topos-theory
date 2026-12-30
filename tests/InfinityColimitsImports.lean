import HigherToposTheory.Chapter2.InfinityColimits

/-!
Narrow-import regressions for HTT §1.2.13. Run with
`lake env lean -DwarningAsError=true tests/InfinityColimitsImports.lean` after building the
Book.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace InfinityColimitsImportTests

noncomputable section

variable {K T C : SSet.{u}}

/-! Definition 1.2.13.4 -/

example (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ LeanFormalizations.Quasicategories.IsInitial _ c :=
  Iff.rfl

example (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ LeanFormalizations.Quasicategories.IsFinal _ c :=
  Iff.rfl

/-! Remark 1.2.13.5 -/

/-! Remark 1.2.13.7 -/

/-! Proposition 1.2.13.8 -/

example (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q) :
    (simplicialUndercategoryOvercategoryIso q p).hom ≫
        simplicialOvercategoryChange (r := q) (overcategoryDiagramTranspose q p) (𝟙 T)
          (simplicialUndercategoryProjection (p ≫ simplicialOvercategoryProjection q))
          (by rw [Category.id_comp, overcategoryDiagramTranspose_projection]) =
      simplicialUndercategoryProjection p :=
  simplicialUndercategoryOvercategoryIso_hom_change q p

end

end InfinityColimitsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isInitial_iff_of_iso,
  ``HigherToposTheory.isInfinityColimit_iff_isColimitCocone,
  ``HigherToposTheory.isInfinityLimit_iff_trivialKanFibrations,
  ``HigherToposTheory.isInfinityColimit_iff_isColimitDiagram,
  ``HigherToposTheory.isInfinityLimit_iff_isLimitDiagram,
  ``HigherToposTheory.fullSubcategory_infinityColimits_eq_bot_or_contractibleKan,
  ``HigherToposTheory.fullSubcategoryPullback_infinityColimits_isEmpty_or_contractibleKan,
  ``HigherToposTheory.isPullback_simplicialUndercategory_fullSubcategory,
  ``HigherToposTheory.isInfinityColimit_of_fullSubcategory,
  ``HigherToposTheory.exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp,
  ``HigherToposTheory.isInfinityColimit_of_isInfinityColimit_postcomp,
  ``HigherToposTheory.isInfinityColimit_iff_isInfinityColimit_postcomp,
  ``HigherToposTheory.isColimitDiagram_iff_isColimitDiagram_comp_projection,
  ``HigherToposTheory.exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp]
