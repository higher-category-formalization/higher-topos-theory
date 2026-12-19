module

import HigherToposTheory.Chapter4.FilteredPointedRightCones
import all Examples.StrictFilteredRightCones

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open StrictFilteredRightConeExamples
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace FilteredPointedRightConeExamples

noncomputable section

private abbrev c := colimit.cocone stages
private theorem c_kan : c.pt.KanComplex := kanComplex_colimit_of_filtered stages stages_kan

-- The strict cocone at the ordinary filtered colimit restricts to the
-- actual diagram whose two-point initial stage collapses to a point.
example :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve ℕ)) ≫
      strictKanCoconeNerve c stages_kan c_kan = strictKanDiagramNerve stages stages_kan :=
  strictKanCoconeNerve_base c stages_kan c_kan

example :
    leftFibrations (strictKanCoconePointedProjection c stages_kan c_kan) :=
  leftFibrations_strictKanCoconePointedProjection c stages_kan c_kan

example :
    simplicialGeometricWeakEquivalences (pullback.fst (strictKanCoconePointedProjection c stages_kan c_kan)
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve ℕ)))) :=
  simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_colimit stages stages_kan

private theorem empty_kan (n : ℕ) : (emptyStages.obj n).KanComplex := kanComplex_const Empty

-- A cocone from empty stages to a point fails the geometric test even
-- over the larger right cone in the actual pointed-spaces classifier.
example : ¬ simplicialGeometricWeakEquivalences
    (pullback.fst (strictKanCoconePointedProjection emptyToPoint empty_kan (kanComplex_const PUnit))
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve ℕ)))) := by
  intro h
  have hc := (simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc
    emptyToPoint empty_kan (kanComplex_const PUnit)).1 h
  have hr : simplicialGeometricWeakEquivalences (relativeNerveCoconeMap emptyToPoint.ι) := by
    rw [← relativeNerveCoconeMap_colimit_desc]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit (colimit.isColimit emptyStages)) hc
  have hp : HigherToposTheory.IsWeaklyContractible Point :=
    (HigherToposTheory.isWeaklyContractible_iff_of_iso
      (stdSimplex.isTerminalObj₀.uniqueUpToIso pointIsTerminal)).1
        (isWeaklyContractible_stdSimplex ⦋0⦌)
  obtain ⟨x⟩ := ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hr).2 hp).nonempty
  let x : RelativeNerve.Simplex emptyStages 0 := x
  exact (SSet.yonedaEquiv (x.value (Fin.last 0)) : Empty).elim

end

end FilteredPointedRightConeExamples
