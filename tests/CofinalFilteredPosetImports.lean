module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``exists_stageCompatible_nerveMap,
  ``exists_cofinal_smallFinalSubcomplexMap,
  ``exists_cofinal_filteredPoset_of_cardinal_le,
  ``exists_cofinal_filteredPoset]

open CategoryTheory SSet

universe u

-- The public theorem supplies the cofinal poset nerves for the continuity test.
example {C D : SSet.{u}} {κ : Cardinal.{u}} {F : C ⟶ D}
    (hC : HasKappaFilteredColimits C κ) [D.Quasicategory]
    (hF : ∀ (A : Type u) [PartialOrder A], IsKappaFiltered (nerve A) κ →
      ∀ c : simplicialRightCone (nerve A) ⟶ C, IsColimitDiagram c →
        IsColimitDiagram (c ≫ F)) :
    IsKappaContinuous F κ := by
  apply (isKappaContinuous_iff_preserves_poset_colimits hC ?_).2 hF
  intro K hK
  obtain ⟨A, inst, j, hA, hj⟩ := exists_cofinal_filteredPoset hK
  exact ⟨A, inst, (isKappaFiltered_nerve_iff hK.2.1).2 hA, j, hj⟩
