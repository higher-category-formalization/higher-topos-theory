module

import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.ReedyCoendExamples

/-!
# Examples for HTT Examples A.2.9.28 and A.2.9.29

Concrete positive and negative witnesses on `SSet.{0}` (equipped with the Kan–Quillen simplicial
model structure) exercising the `module`-exported API of
`HigherToposTheory.Chapter1.ReedyCoendExamples` built directly on the mounted
`ReedyCategory.reedyModelCategory` and `ReedyCategory.coendBifunctor`:

1. **HTT Example A.2.9.28**: `∫_Δ : (Δ ⥤ SSet.{0}) ⥤ (Δᵒᵖ ⥤ SSet.{0}) ⥤ SSet.{0}` is a left
   Quillen bifunctor for the mounted Reedy model structures, the Reedy model structure on
   bisimplicial sets agrees with the injective model structure of Example A.2.9.21, and evaluating
   at the Reedy cofibrant cosimplicial object `Δ•` yields a Quillen adjunction from bisimplicial
   sets to `SSet.{0}`.
2. **HTT Example A.2.9.29 (positive)**: `∫_{Δᵒᵖ}` is a left Quillen bifunctor for the mounted
   Reedy model structures, `Δ• ⟶ 1` is a Reedy cofibrant replacement, `∫_{Δᵒᵖ}(-, 1) ≅ colim`,
   geometric realization `|·| = ∫_{Δᵒᵖ}(-, Δ•)` is a left Quillen functor for the Reedy model
   structure, and on `A = SSet.{0}` it agrees with both `BisimplicialDiagonal.realization` and
   `SimplicialHomotopyColimitRealization.realizationFunctor` preserving cowedge legs.
3. **HTT Example A.2.9.29 (projective vs Reedy contrast)**: `colim` and `∫_{Δᵒᵖ}(-, 1)` ARE left
   Quillen for the projective Kan–Quillen model structure `projectiveKanQuillenModelCategory Δᵒᵖ`,
   whereas for the mounted Reedy model structure `∂Δ[1] ⋙ const ⟶ Δ[1] ⋙ const` is a Reedy
   cofibration whose colimit fails to be a Kan–Quillen cofibration, witnessing that neither `colim`
   nor `∫_{Δᵒᵖ}(-, 1)` is left Quillen for the Reedy model structure.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite HigherToposTheory
open HigherToposTheory.ReedyCategory HigherToposTheory.ReedyCoendExamples SSet
open scoped Simplicial MonoidalClosed

namespace HigherToposTheory.Examples.ReedyCoendExamples

private theorem sset_isEnrichedModelCategory :
    letI : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
      MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    letI := kanQuillenModelCategory.{0}
    haveI := kanQuillen_isMonoidalModelCategory.{0}
    IsEnrichedModelCategory SSet.{0} SSet.{0} := by
  let : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
    MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  let := kanQuillenModelCategory.{0}
  have := kanQuillen_isMonoidalModelCategory.{0}
  exact isEnrichedModelCategory_self

private noncomputable def ssetSelfCotensors :
    letI : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
      MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    EnrichedCotensors SSet.{0} SSet.{0} :=
  letI : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
    MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  letI := kanQuillenModelCategory.{0}
  selfEnrichedCotensors kanQuillen_isMonoidalModelCategory.{0}.tensorRight_isLeftAdjoint

/-- Positive witness for HTT Example A.2.9.28 on `A = SSet.{0}`:
1. `cosimplicialCoendBifunctor` is a left Quillen bifunctor (both curried and uncurried);
2. the mounted Reedy model structure on bisimplicial sets equals the injective model structure of
   Example A.2.9.21;
3. fixing the Reedy cofibrant cosimplicial object `Δ•` produces a Quillen adjunction from
   bisimplicial sets to `SSet.{0}`. -/
example :
    letI : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
      MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    letI : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    haveI : HasLimitsOfSize.{0, 0} SSet.{0} := hasLimitsOfSizeShrink.{0, 0, 0, 0} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{0} := hasColimitsOfSizeShrink.{0, 0, 0, 0} _
    letI : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{0}) :=
      reedyCategoryWithCofibrations simplexReedyCategory SSet.{0}
    letI : CategoryWithFibrations (SimplexCategory ⥤ SSet.{0}) :=
      reedyCategoryWithFibrations simplexReedyCategory SSet.{0}
    letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{0}) :=
      reedyCategoryWithWeakEquivalences SimplexCategory SSet.{0}
    letI := reedyModelCategory simplexReedyCategory SSet.{0}
      simplexReedyCategory_hasTrivialEndomorphisms
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
      reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{0}
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
      reedyCategoryWithFibrations simplexReedyCategory.op SSet.{0}
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
      reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{0}
    letI := reedyModelCategory simplexReedyCategory.op SSet.{0}
      simplexReedyCategory_hasTrivialEndomorphisms.op
    IsLeftQuillenBifunctor (cosimplicialCoendBifunctor (selfEnrichedTensors SSet.{0})) ∧
      IsLeftQuillenProductBifunctor.{0}
        (Functor.uncurry.obj (cosimplicialCoendBifunctor (selfEnrichedTensors SSet.{0}))) ∧
      (cofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) =
          injectiveCofibrations SimplexCategoryᵒᵖ SSet.{0} ∧
        fibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) =
          injectiveFibrations SimplexCategoryᵒᵖ SSet.{0} ∧
        weakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{0}) =
          diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{0}) ∧
      IsQuillenAdjunction
        (cosimplicialCoendAdjunction (selfEnrichedTensors SSet.{0}) SSet.stdSimplex.{0}) := by
  let : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
    MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  have : HasLimitsOfSize.{0, 0} SSet.{0} := hasLimitsOfSizeShrink.{0, 0, 0, 0} _
  have : HasColimitsOfSize.{0, 0} SSet.{0} := hasColimitsOfSizeShrink.{0, 0, 0, 0} _
  refine ⟨?_, ?_, bisimplicialReedyModelCategory_eq_injective.{0}, ?_⟩
  · exact isLeftQuillenBifunctor_cosimplicialCoend sset_isEnrichedModelCategory
      (selfEnrichedTensors SSet.{0})
  · exact isLeftQuillenProductBifunctor_cosimplicialCoend sset_isEnrichedModelCategory
      (selfEnrichedTensors SSet.{0})
  · exact isQuillenAdjunction_cosimplicialCoend sset_isEnrichedModelCategory
      (selfEnrichedTensors SSet.{0}) SSet.stdSimplex.{0} isCofibrant_stdSimplex_reedy.{0}

/-- Positive witness for HTT Example A.2.9.29 on `A = SSet.{0}`:
1. `simplicialCoendBifunctor` is a left Quillen bifunctor for the mounted Reedy model structures;
2. `Δ•` is Reedy cofibrant and `Δ• ⟶ 1` is a Reedy weak equivalence;
3. geometric realization `|·| = ∫_{Δᵒᵖ}(-, Δ•)` is a left Quillen functor for the Reedy model
   structure, agrees with `BisimplicialDiagonal.realization`, and agrees leg-for-leg with
   `SimplicialHomotopyColimitRealization.realizationFunctor`. -/
example :
    letI : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
      MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    letI : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    haveI : HasLimitsOfSize.{0, 0} SSet.{0} := hasLimitsOfSizeShrink.{0, 0, 0, 0} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{0} := hasColimitsOfSizeShrink.{0, 0, 0, 0} _
    (letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{0};
      letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithFibrations simplexReedyCategory.op SSet.{0};
      letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{0};
      letI := reedyModelCategory simplexReedyCategory.op SSet.{0}
        simplexReedyCategory_hasTrivialEndomorphisms.op;
      letI : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithCofibrations simplexReedyCategory SSet.{0};
      letI : CategoryWithFibrations (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithFibrations simplexReedyCategory SSet.{0};
      letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithWeakEquivalences SimplexCategory SSet.{0};
      letI := reedyModelCategory simplexReedyCategory SSet.{0}
        simplexReedyCategory_hasTrivialEndomorphisms;
      IsLeftQuillenBifunctor (simplicialCoendBifunctor (selfEnrichedTensors SSet.{0}))) ∧
    (letI : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithCofibrations simplexReedyCategory SSet.{0};
      letI : CategoryWithFibrations (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithFibrations simplexReedyCategory SSet.{0};
      letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithWeakEquivalences SimplexCategory SSet.{0};
      letI := reedyModelCategory simplexReedyCategory SSet.{0}
        simplexReedyCategory_hasTrivialEndomorphisms;
      IsCofibrant SSet.stdSimplex.{0} ∧ WeakEquivalence simplexTerminalAugmentation.{0}) ∧
    (letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{0};
      letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithFibrations simplexReedyCategory.op SSet.{0};
      letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{0};
      letI := reedyModelCategory simplexReedyCategory.op SSet.{0}
        simplexReedyCategory_hasTrivialEndomorphisms.op;
      IsQuillenAdjunction
        (geometricRealizationAdjunction (selfEnrichedTensors SSet.{0}) ssetSelfCotensors)) ∧
    Nonempty ((geometricRealization (selfEnrichedTensors SSet.{0})).obj
        reedyColimCounterexampleTarget.{0} ≅
      BisimplicialDiagonal.realization reedyColimCounterexampleTarget.{0}) ∧
    (∀ (X : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (m : SimplexCategory),
      coendBifunctor.ι SimplicialHomotopyColimitRealization.ssetTensorCotensor.{0}.tensor.flip
          SSet.stdSimplex.{0} X m ≫
        (coendRealizationIsoWeightedRealization
          SimplicialHomotopyColimitRealization.ssetTensorCotensor.{0}).hom.app X =
      SimplicialHomotopyColimitRealization.weightedCoendι
        SimplicialHomotopyColimitRealization.ssetTensorCotensor.{0} X SSet.stdSimplex.{0} m) := by
  let : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
    MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  have : HasLimitsOfSize.{0, 0} SSet.{0} := hasLimitsOfSizeShrink.{0, 0, 0, 0} _
  have : HasColimitsOfSize.{0, 0} SSet.{0} := hasColimitsOfSizeShrink.{0, 0, 0, 0} _
  refine ⟨?_, ⟨isCofibrant_stdSimplex_reedy.{0}, weakEquivalence_simplexTerminalAugmentation_reedy.{0}⟩,
    ?_, ⟨geometricRealizationSelfIso.{0} reedyColimCounterexampleTarget.{0}⟩, fun X m ↦ ?_⟩
  · exact isLeftQuillenBifunctor_simplicialCoend sset_isEnrichedModelCategory
      (selfEnrichedTensors SSet.{0})
  · exact isQuillenAdjunction_geometricRealization_reedy sset_isEnrichedModelCategory
      (selfEnrichedTensors SSet.{0}) ssetSelfCotensors
  · exact ι_coendBifunctorIsoWeightedCoend_hom
      SimplicialHomotopyColimitRealization.ssetTensorCotensor.{0} SSet.stdSimplex.{0} X m

/-- Positive vs negative contrast for HTT Example A.2.9.29 on `A = SSet.{0}`:
- `∫_{Δᵒᵖ}(-, 1)` is naturally isomorphic to `colim`;
- BOTH `colim` and `∫_{Δᵒᵖ}(-, 1)` are left Quillen for the projective Kan–Quillen model structure
  `projectiveKanQuillenModelCategory SimplexCategoryᵒᵖ`;
- NEITHER `colim` nor `∫_{Δᵒᵖ}(-, 1)` is left Quillen for the mounted Reedy model structure,
  witnessed directly by `reedyColimCounterexampleMap : ∂Δ[1] ⋙ const ⟶ Δ[1] ⋙ const` being a
  Reedy cofibration whose colimit fails to be a Kan–Quillen cofibration. -/
example :
    letI : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
      MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    letI : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    haveI : HasLimitsOfSize.{0, 0} SSet.{0} := hasLimitsOfSizeShrink.{0, 0, 0, 0} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{0} := hasColimitsOfSizeShrink.{0, 0, 0, 0} _
    Nonempty ((simplicialCoendBifunctor (selfEnrichedTensors SSet.{0})).flip.obj
        simplexTerminalDiagram.{0} ≅ colim) ∧
    (letI := projectiveKanQuillenModelCategory SimplexCategoryᵒᵖ;
      IsQuillenAdjunction (colimConstAdj (J := SimplexCategoryᵒᵖ) (C := SSet.{0})) ∧
      IsQuillenAdjunction (simplicialCoendAdjunction
        (selfEnrichedTensors SSet.{0}) ssetSelfCotensors simplexTerminalDiagram.{0})) ∧
    (letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{0};
      letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithFibrations simplexReedyCategory.op SSet.{0};
      letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{0};
      letI := reedyModelCategory simplexReedyCategory.op SSet.{0}
        simplexReedyCategory_hasTrivialEndomorphisms.op;
      Cofibration reedyColimCounterexampleMap.{0} ∧
      ¬ Cofibration (colim.map reedyColimCounterexampleMap.{0}) ∧
      ¬ IsQuillenAdjunction (colimConstAdj (J := SimplexCategoryᵒᵖ) (C := SSet.{0})) ∧
      ¬ IsQuillenAdjunction (simplicialCoendAdjunction
        (selfEnrichedTensors SSet.{0}) ssetSelfCotensors simplexTerminalDiagram.{0})) := by
  let : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
    MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  have : HasLimitsOfSize.{0, 0} SSet.{0} := hasLimitsOfSizeShrink.{0, 0, 0, 0} _
  have : HasColimitsOfSize.{0, 0} SSet.{0} := hasColimitsOfSizeShrink.{0, 0, 0, 0} _
  refine ⟨⟨simplicialCoendTerminalIso (selfEnrichedTensors SSet.{0})⟩, ⟨?_, ?_⟩,
    ⟨reedyColimCounterexampleMap_reedyCofibration.{0},
      not_cofibration_colim_reedyColimCounterexampleMap.{0},
      not_isQuillenAdjunction_colim_reedy.{0},
      not_isQuillenAdjunction_coendTerminal_reedy
        (selfEnrichedTensors SSet.{0}) ssetSelfCotensors⟩⟩
  · exact isQuillenAdjunction_colim_projective
      (projectiveKanQuillenModelCategory SimplexCategoryᵒᵖ)
      (projectiveKanQuillenModelCategory_fibrations SimplexCategoryᵒᵖ)
      (projectiveKanQuillenModelCategory_weakEquivalences SimplexCategoryᵒᵖ)
  · exact isQuillenAdjunction_coendTerminal_projective
      (selfEnrichedTensors SSet.{0}) ssetSelfCotensors
      (projectiveKanQuillenModelCategory SimplexCategoryᵒᵖ)
      (projectiveKanQuillenModelCategory_fibrations SimplexCategoryᵒᵖ)
      (projectiveKanQuillenModelCategory_weakEquivalences SimplexCategoryᵒᵖ)

/-- Regression verifying the three mounted Reedy model classes `(C)`, `(F)`, `(W)` on both
`SimplexCategory ⥤ SSet.{0}` and `SimplexCategoryᵒᵖ ⥤ SSet.{0}`. -/
example :
    letI : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    haveI : HasLimitsOfSize.{0, 0} SSet.{0} := hasLimitsOfSizeShrink.{0, 0, 0, 0} _
    haveI : HasColimitsOfSize.{0, 0} SSet.{0} := hasColimitsOfSizeShrink.{0, 0, 0, 0} _
    (letI : CategoryWithCofibrations (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithCofibrations simplexReedyCategory SSet.{0};
      letI : CategoryWithFibrations (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithFibrations simplexReedyCategory SSet.{0};
      letI : CategoryWithWeakEquivalences (SimplexCategory ⥤ SSet.{0}) :=
        reedyCategoryWithWeakEquivalences SimplexCategory SSet.{0};
      letI := reedyModelCategory simplexReedyCategory SSet.{0}
        simplexReedyCategory_hasTrivialEndomorphisms;
      cofibrations (SimplexCategory ⥤ SSet.{0}) =
          reedyCofibrations simplexReedyCategory SSet.{0} ∧
        fibrations (SimplexCategory ⥤ SSet.{0}) =
          reedyFibrations simplexReedyCategory SSet.{0} ∧
        weakEquivalences (SimplexCategory ⥤ SSet.{0}) =
          diagramWeakEquivalences SimplexCategory SSet.{0}) ∧
    (letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithCofibrations simplexReedyCategory.op SSet.{0};
      letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithFibrations simplexReedyCategory.op SSet.{0};
      letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
        reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ SSet.{0};
      letI := reedyModelCategory simplexReedyCategory.op SSet.{0}
        simplexReedyCategory_hasTrivialEndomorphisms.op;
      cofibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) =
          reedyCofibrations simplexReedyCategory.op SSet.{0} ∧
        fibrations (SimplexCategoryᵒᵖ ⥤ SSet.{0}) =
          reedyFibrations simplexReedyCategory.op SSet.{0} ∧
        weakEquivalences (SimplexCategoryᵒᵖ ⥤ SSet.{0}) =
          diagramWeakEquivalences SimplexCategoryᵒᵖ SSet.{0}) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end HigherToposTheory.Examples.ReedyCoendExamples
