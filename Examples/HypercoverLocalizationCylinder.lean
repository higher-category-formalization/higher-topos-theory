module

import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import HigherToposTheory.Chapter6.LocalModelStructure.Main
import HigherToposTheory.Chapter1.SmallObjectPreservation
import all Examples.HypercoverMappingTransformations

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisLocalizedComparison

open LocalModelStructure CoherentHypercoverIndex

attribute [local instance] kanQuillenModelCategory diagramSimplicialEnrichment

private def boolTest : KanCat.{0} := ⟨K, kanComplex_const Bool⟩

/-- The Boolean coefficient on the codiscrete two-object site admits the literal
localization triangle. Its strict marked coordinate moves under Boolean negation. -/
theorem exists_booleanSite_localizationTriangle :
    ∃ (M : ModelCategory (Siteᵒᵖ ⥤ SSet.{0}))
      (hMcof : letI := M; cofibrations (Siteᵒᵖ ⥤ SSet.{0}) = injectiveCofibrations Siteᵒᵖ SSet.{0})
      (hMw : letI := M; weakEquivalences (Siteᵒᵖ ⥤ SSet.{0}) = localEquivalences J)
      (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Siteᵒᵖ ⥤ SSet.{0})) (fibrations _)),
      Nonempty (Edge.CompStruct
        ((functorSimplicialSetEdgeEquiv _ _).symm
          (comparisonCylinder (X := base) M dM hMcof hMw boolTest))
        ((functorSimplicialSetEdgeEquiv _ _).symm (augmentationHomotopy (J := J) (X := base) M dM boolTest))
        ((functorSimplicialSetEdgeEquiv _ _).symm (coefficientHomotopy (J := J) (X := base) M dM boolTest))) ∧
      (coefficientTransformation (A := H) flip).app (op (complete cover)) ≠
        (coefficientTransformation (A := H) (𝟙 P)).app (op (complete cover)) := by
  obtain ⟨M, hMcof, hMw, _, hComb, _⟩ := exists_localModelStructure J
  let := M
  obtain ⟨G, hG, hGcof⟩ := hComb.exists_generatingTrivialCofibrations
  have := hComb.isLocallyPresentable
  have hGfib := (trivialCofibrations_eq_weakSaturation_iff_rlp G).1 hGcof
  have : HasFunctorialFactorization (trivialCofibrations (Siteᵒᵖ ⥤ SSet.{0})) (fibrations _) := by
    rw [hGcof, ← hGfib]
    exact hasFunctorialFactorization_smallObject G
  let dM := functorialFactorizationData (trivialCofibrations (Siteᵒᵖ ⥤ SSet.{0})) (fibrations _)
  exact ⟨M, hMcof, hMw, dM, comparisonCylinder_triangle (X := base) M dM hMcof hMw boolTest,
    coefficientTransformation_moves⟩

end HigherToposTheory.HoyoisLocalizedComparison
