module

import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.HypercoverLocalizationCylinder
import all Examples.HypercoverMappingTransformations

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisLocalizedComparison

open StrictHypercoverMapping LocalModelStructure HypercoverIndex CoherentHypercoverIndex
open DerivedHypercoverColimit HoyoisFullDHI
open HypercoverFiniteRefinement (representableSSet)

attribute [local instance] kanQuillenModelCategory diagramSimplicialEnrichment

private def baseTerminal : IsTerminal base :=
  IsTerminal.ofUniqueHom (fun _ => PUnit.unit) (fun _ _ => Subsingleton.elim _ _)

/-- With the chosen model data on the two-object site, the fixed Boolean comparison reaches
the right mapping space from the localized original terminal representable. At its strict
split cover the false coordinate actually moves under Boolean negation. -/
theorem boolean_globalSections_comparison :
    let D := fixedGlobalSectionsSiteData J
    let π := namedGlobalSections J baseTerminal D.a D.L D.ha D.hL D.haLex D.hLLex
    let x := hypercompleteVertex J D.M D.hMcof D.dM D.F (representableSSet base)
    let Y := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan boolTest))
    IsFinal (Hypersheaves J) x ∧
      (∃ (q : simplicialRightCone (IndexNerve (ObjectClass.all J base)).op ⟶ spaces.{0})
        (_ : colimitConeDiagram q = coefficientDiagram J base boolTest),
        IsColimitDiagram q ∧
          ∃ hY : Y.KanComplex,
            Nonempty (Edge (spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up (colimitConeApex q)))
              (spaces.ofKan ⟨Y, hY⟩))) ∧
      (coefficientTransformation (A := H) flip).app (op (complete cover)) ≠
        (coefficientTransformation (A := H) (𝟙 P)).app (op (complete cover)) := by
  obtain ⟨hx, hY, _, _, q, hq, hc, _, _, _, _, _, _, _, _, _, g, _, _⟩ :=
    exists_fixedFullSplitGlobalSectionsComparison_of_site J base baseTerminal boolTest
  exact ⟨hx, ⟨q, hq, hc, hY, ⟨g⟩⟩, coefficientTransformation_moves⟩

end HigherToposTheory.HoyoisLocalizedComparison
