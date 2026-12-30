module
import HigherToposTheory.Chapter5.IndObjectResolutions

/-!
Narrow-import witness for HTT Lemma 5.5.8.14. The terms of the simplicial object are objects of
`Ind(C)` in the sense of HTT Definition 5.3.5.1, and `IsFilteredColimitOfRepresentables` unfolds for
a `module` importer.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace IndObjectResolutionsImportTests

-- Every vertex of the subcomplex `indObjects` is the colimit of a small filtered diagram which
-- factors through the Yoneda embedding.
example {C : SSet.{u}} [C.Quasicategory]
    (x : (indObjects C Cardinal.aleph0.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (d : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
      (q : simplicialRightCone K ⟶ printedPresheaves C), IsKappaFiltered K Cardinal.aleph0.{u} ∧
        IsColimitDiagram q ∧ simplicialRightConeDiagram.app K ≫ q = d ≫ printedYonedaEmbedding C ∧
          colimitConeApex q = x.val := by
  obtain ⟨K, d, q, -, hK, hq, hd, hx⟩ := (isFilteredColimitOfRepresentables_iff_isIndObject _).2
    ((mem_indObjects_obj_zero C _ x.val).1 x.property)
  exact ⟨K, d, q, hK, hq, hd, hx⟩

end IndObjectResolutionsImportTests

/-! Resolve this name explicitly to keep the name check. -/
example : List Lean.Name :=
  [``HigherToposTheory.productPreservingPresheafObjects_iff_exists_simplicialIndObject]
