module

import HigherToposTheory.Chapter3.EnrichedHomWordComparison

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.EnrichedHomWordComparison
open LeanFormalizations.Quasicategories
open EnrichedHomWordBoundary RightMappingComparison SimplicialWalkingArrow
open scoped Simplicial
attribute [local instance] enrichedFunctorCategory

private abbrev attachingBoundary := horn.{0} 1 (0 : Fin 2)

private noncomputable abbrev oldComparison := walkingSimplicialArrow.map attachingBoundary.ι

-- The old forward Hom is the one-vertex horn. The new arrow attaches an interval
-- along that same endpoint. Changing the old forward Hom to the interval is
-- locally a weak equivalence, and the comparison keeps the new generator.
example :
    let x : asSCat (attachingBoundary : SSet.{0}) := .source
    let y : asSCat (attachingBoundary : SSet.{0}) := .target
    let h : (attachingBoundary : SSet.{0}) ⟶ (x ⟶[SSet.{0}] y) := 𝟙 _
    SimplicialFunctor.IsGeometricEquivalence (quotientFunctor oldComparison x y attachingBoundary h) ∧
      enrichedWordQuotientGeneratorMap h ≫
        (quotientFunctor oldComparison x y attachingBoundary h).map x y =
        enrichedWordQuotientGeneratorMap (h ≫ oldComparison.map x y) := by
  intro x y h
  refine ⟨quotientFunctor_isGeometricEquivalence oldComparison x y attachingBoundary h ?_,
    quotientFunctor_generator oldComparison x y attachingBoundary h⟩
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  constructor
  · rw [SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory]
    rintro (a | a) (b | b)
    · change IsIso (toKanHomotopyCategory.map (𝟙 _))
      infer_instance
    · change IsIso (toKanHomotopyCategory.map attachingBoundary.ι)
      exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions
          (anodyneExtensions.horn_ι (0 : Fin 2)))
    · change IsIso (toKanHomotopyCategory.map (𝟙 _))
      infer_instance
    · change IsIso (toKanHomotopyCategory.map (𝟙 _))
      infer_instance
  · apply Functor.essSurj_of_surj
    rintro (b | b)
    · exact ⟨SimplicialComponents.of x, rfl⟩
    · exact ⟨SimplicialComponents.of y, rfl⟩
