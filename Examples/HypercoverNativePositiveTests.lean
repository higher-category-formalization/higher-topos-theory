module

import HigherToposTheory.Chapter7.HypercoverNativePositiveTests
import all Examples.HypercoverFixedGlobalSectionsComparison
import all Examples.HypercoverLocalizationCylinder
import all Examples.HypercoverMappingTransformations

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisLocalizedComparison

open HoyoisFullDHI HoyoisTestSpaceNaturality StrictHypercoverMapping

noncomputable section

/-- The native tests assemble on the original site and the Boolean flip
moves its original coefficient coordinate. -/
theorem boolean_boundedActualProComparison_isIso_of_splitPositive
    (hPositive : let D := fixedGlobalSectionsSiteData J
      ∀ K : KanCat.{0}, NativeSplitPositiveAt D.M D.dM D.hMcof D.hMw (X := base) K) :
    let D := fixedGlobalSectionsSiteData J
    IsIso (homMk (boundedActualProComparison J baseTerminal D.a D.L D.ha D.hL D.haLex D.hLLex)) ∧
      readMark (𝟙 _) = false ∧ readMark (simplicialPresheafMappingPostcomp W flip) = true := by
  exact ⟨boundedActualProComparison_isIso_of_site_splitPositive J baseTerminal hPositive, rfl, rfl⟩

end

end HigherToposTheory.HoyoisLocalizedComparison
