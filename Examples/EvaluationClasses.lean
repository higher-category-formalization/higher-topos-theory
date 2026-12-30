module

import HigherToposTheory.Chapter3.EnrichedModel.EvaluationClasses
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Proposition A.3.4.13 for an excellent model category: the hypotheses are met

`HigherToposTheory.EnrichedModel.EvaluationMap.bijective_compEvaluation` is stated for an
arbitrary excellent model category `S`. Here it is applied to the Kan–Quillen model structure on
simplicial sets, which is excellent (`isExcellentModelCategory_kan`), with `A = sSet` enriched over
itself by internal homs (a combinatorial simplicial model category), `C` the walking arrow with
mapping space `Δ[1]` and `D` the walking arrow with mapping space `∂Δ[1]`, which is not cofibrant
in the reduction to a cofibrant `D'`. The remaining instance arguments of the statement are all
consequences of excellence and are supplied from `isExcellentModelCategory_kan`.

For the same data, the evaluation of a family `g : D → U°` of fibrant-cofibrant diagrams is the
uncurried family: its value at `(x, d)` is `g(d)(x)`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.EvaluationMap

namespace HigherToposTheory.Examples.EvaluationClasses

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorRight X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  isExcellentModelCategory_kan.{0}.weakEquivalences_isMonoidal

local instance : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

open scoped Simplicial

-- `sSet` is enriched over itself by its internal hom here, not by Mathlib's simplicial
-- structure `[n] ↦ Hom(X ⊗ Δ[n], Y)`.
attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The Kan–Quillen model structure on simplicial sets is combinatorial. -/
theorem sSet_isCombinatorial : IsCombinatorialModelCategory.{0} SSet.{0} :=
  ⟨KanModelStructure.combinatorial.1,
    ⟨_, KanModelStructure.combinatorial.2.1, KanModelStructure.combinatorial.2.2.2.1⟩,
    ⟨_, KanModelStructure.combinatorial.2.2.1, KanModelStructure.combinatorial.2.2.2.2⟩⟩

/-- Simplicial sets, self-enriched, form a simplicial model category. -/
theorem sSet_isEnriched : IsEnrichedModelCategory SSet.{0} SSet.{0} := isEnrichedModelCategory_self

/-- The walking arrow with mapping space `Δ[1]`. -/
abbrev arrowΔ : EnrichedCat.{0, 1, 0} SSet.{0} := walkingArrow (Δ[1] : SSet.{0})

/-- The walking arrow with mapping space `∂Δ[1]`. -/
abbrev arrowBoundary : EnrichedCat.{0, 1, 0} SSet.{0} := walkingArrow (∂Δ[1] : SSet.{0})

/-- The projective model structure on `sSet^C` (Proposition A.3.3.2), from the general
`exists_projectiveModel`. -/
@[instance_reducible] def sSetProjective (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) :=
  (exists_projectiveModel isExcellentModelCategory_kan sSet_isCombinatorial sSet_isEnriched
    C).choose

local instance (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) := sSetProjective C

theorem sSetProjective_isProjective (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    IsProjectiveModel SSet.{0} C SSet.{0} :=
  (exists_projectiveModel isExcellentModelCategory_kan sSet_isCombinatorial sSet_isEnriched
    C).choose_spec

/-- `sSet^C`, with the projective model structure, is a combinatorial simplicial model category,
so `(sSet^C)°` is defined through its chunks. -/
example : IsCombinatorialModelCategory.{0} (EnrichedFunctorCategory SSet.{0} arrowΔ SSet.{0}) ∧
    IsEnrichedModelCategory SSet.{0} (EnrichedFunctorCategory SSet.{0} arrowΔ SSet.{0}) :=
  diagram_isCombinatorial isExcellentModelCategory_kan arrowΔ sSet_isCombinatorial
    sSet_isEnriched (sSetProjective_isProjective _)

/-- Proposition A.3.4.13 for the excellent model category of Kan complexes, `A = sSet`, `C` the
walking arrow with mapping space `Δ[1]` and `D` the walking arrow with mapping space `∂Δ[1]`:
composition with the evaluation is a bijection
`Hom_{hCat_Δ}(D, (sSet^C)°) → Hom_{hCat_Δ}(C ⊗ D, sSet°)`. -/
example : Function.Bijective (compEvaluation isExcellentModelCategory_kan sSet_isCombinatorial
    sSet_isEnriched arrowΔ (sSetProjective_isProjective _) arrowBoundary) :=
  bijective_compEvaluation isExcellentModelCategory_kan sSet_isCombinatorial sSet_isEnriched _
    (sSetProjective_isProjective _) _

/-- On the class of a family `g : D → U°` of fibrant-cofibrant diagrams, composition with the
evaluation is the class of the uncurried family, whose value at `(x, d)` is `g(d)(x)`. -/
example (U : ObjectProperty (EnrichedFunctorCategory SSet.{0} arrowΔ SSet.{0}))
    [Small.{0} U.FullSubcategory] (hU : EnrichedChunk.IsChunk SSet.{0} U)
    (g : EnrichedFunctor SSet.{0} arrowBoundary (bifibrantPart U).FullSubcategory) (x : arrowΔ)
    (d : arrowBoundary) :
    compEvaluation isExcellentModelCategory_kan sSet_isCombinatorial sSet_isEnriched arrowΔ
        (sSetProjective_isProjective _) arrowBoundary
        (Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U hU g)) =
        Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan _
          (isChunk_evaluationChunk isExcellentModelCategory_kan sSet_isCombinatorial
            sSet_isEnriched arrowΔ U)
          (corestrict (DiagramCurrying.uncurry (g.comp SSet.{0}
            (fullSubcategoryInclusion SSet.{0} _))) _
            (fun X ↦ evaluationChunk_values isExcellentModelCategory_kan sSet_isCombinatorial
              sSet_isEnriched arrowΔ (sSetProjective_isProjective _) U (g.obj X.2) X.1))) ∧
      ((corestrict (DiagramCurrying.uncurry (g.comp SSet.{0}
            (fullSubcategoryInclusion SSet.{0} _))) _
            (fun X ↦ evaluationChunk_values isExcellentModelCategory_kan sSet_isCombinatorial
              sSet_isEnriched arrowΔ (sSetProjective_isProjective _) U (g.obj X.2) X.1)).obj
          ⟨x, d⟩).obj = (g.obj d).obj.toEnrichedFunctor.obj x :=
  ⟨congrArg (Quot.mk _) (compEvaluationRep_ofFunctor isExcellentModelCategory_kan
    sSet_isCombinatorial sSet_isEnriched arrowΔ (sSetProjective_isProjective _) U hU g), rfl⟩

end

end HigherToposTheory.Examples.EvaluationClasses
