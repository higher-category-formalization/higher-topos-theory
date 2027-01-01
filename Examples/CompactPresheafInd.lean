module

import HigherToposTheory.Chapter5.CompactPresheafInd
import HigherToposTheory.Chapter5.IndEquivalenceCriterion
import HigherToposTheory.Chapter5.PresheafCompactObjects
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-! The alternate compact-presheaf Ind-equivalence proof on the walking arrow. -/

open CategoryTheory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

/-- Choose the alternate compact model of the walking arrow and extend its actual inclusion
along Ind Yoneda. The resulting extension is a categorical equivalence by the alternate proof. -/
example : ∃ (D : SSet.{0}) (hD : D.Quasicategory),
    letI := hD
    ∃ (i : (SSet.uliftFunctor.{1, 0}).obj D ⟶
        (printedCompactPresheaves (Δ[1] : SSet.{0}) Cardinal.aleph0.{0}).toSSet)
      (F : (indObjects D Cardinal.aleph0.{0}).toSSet ⟶ printedPresheaves (Δ[1] : SSet.{0})),
      SimplicialMap.IsCategoricalEquivalence i ∧
      PreservesSmallKappaFilteredColimits.{1, 0, 0} F Cardinal.aleph0.{0} ∧
      SSet.functionSpaceIsoClass (printedIndYoneda D Cardinal.isRegular_aleph0.{0} ≫ F) =
        SSet.functionSpaceIsoClass
          (i ≫ (printedCompactPresheaves (Δ[1] : SSet.{0}) Cardinal.aleph0.{0}).ι) ∧
      SimplicialMap.IsCategoricalEquivalence F := by
  letI : (Δ[1] : SSet.{0}).Quasicategory :=
    (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0, 0}
      Cardinal.isRegular_aleph0.{0}).quasicategory
  obtain ⟨D, hD, i, hi⟩ :=
    exists_small_equivalence_printedCompactPresheaves (Δ[1] : SSet.{0}) Cardinal.isRegular_aleph0.{0}
  letI : D.Quasicategory := hD
  obtain ⟨F, hF, hFi⟩ := IndEquivalenceCriterion.exists_kappaContinuous_extension D
    Cardinal.isRegular_aleph0.{0}
    (hasSmallKappaFilteredColimits_printedPresheaves_of_regular (Δ[1] : SSet.{0})
      Cardinal.isRegular_aleph0.{0})
    (i ≫ (printedCompactPresheaves (Δ[1] : SSet.{0}) Cardinal.aleph0.{0}).ι)
  have hF' : PreservesSmallKappaFilteredColimits.{1, 0, 0} F Cardinal.aleph0.{0} := by
    intro K _ hK c hc
    exact hF.preserves_colimit hK c hc
  have hEq := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hFi
  exact ⟨D, hD, i, F, hi, hF', hEq, printedCompactPresheafInd_equivalence
    (Δ[1] : SSet.{0}) Cardinal.isRegular_aleph0.{0} i hi F hF' hEq⟩

end
