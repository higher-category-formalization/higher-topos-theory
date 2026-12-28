module

import HigherToposTheory.Chapter7.HypercoverNativePositive
import all Examples.HypercoverFixedGlobalSectionsComparison
import all Examples.HypercoverLocalizationCylinder
import all Examples.HypercoverMappingTransformations

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisLocalizedComparison

open StrictHypercoverMapping HypercoverIndex CoherentHypercoverIndex
open DerivedHypercoverColimit HoyoisFullDHI
open HypercoverFiniteRefinement (representableSSet)

noncomputable section

/-- The positive-degree split receiver applies to the native full-DHI edge
for the Boolean coefficient and its moving original stage coordinate. -/
theorem boolean_nativeGlobalSections_equivalence_of_splitPositive
    (hPositive : let D := fixedGlobalSectionsSiteData J
      NativeSplitPositiveAt D.M D.dM D.hMcof D.hMw (X := base) boolTest) :
    let D := fixedGlobalSectionsSiteData J
    let π := namedGlobalSections J baseTerminal D.a D.L D.ha D.hL D.haLex D.hLLex
    let x := hypercompleteVertex J D.M D.hMcof D.dM D.F (representableSSet base)
    let Y := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan boolTest))
    IsFinal (Hypersheaves J) x ∧
      (∃ (q : simplicialRightCone (IndexNerve (ObjectClass.all J base)).op ⟶ spaces.{0})
        (_ : colimitConeDiagram q = coefficientDiagram J base boolTest),
        IsColimitDiagram q ∧
          ∃ (hY : Y.KanComplex)
            (g : Edge (spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up (colimitConeApex q)))
              (spaces.ofKan ⟨Y, hY⟩)),
            Function.Bijective (mapπ₀ (spacesHom g).hom) ∧
              IsEquivalenceEdge (SSet.yonedaEquiv.symm g.edge)) ∧
      readMark (𝟙 _) = false ∧ readMark (simplicialPresheafMappingPostcomp W flip) = true := by
  obtain ⟨hx, hY, _, _, q, hq, hc, _, _, g, _, _, _, _, h₀, he⟩ :=
    exists_nativeGlobalSections_equivalence_of_site J base baseTerminal boolTest hPositive
  exact ⟨hx, ⟨q, hq, hc, hY, g, h₀, he⟩, rfl, rfl⟩

end

end HigherToposTheory.HoyoisLocalizedComparison
