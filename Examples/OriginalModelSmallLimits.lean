module

import HigherToposTheory.Chapter4.OriginalModelSmallLimits
import HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all Examples.BifibrantSmallFullHomTests
import all Examples.KanQuillenConeMappingTests
import all Examples.OriginalModelSmallColimits

/-!
# Moving limits in the original nerves

The actual precomposition cones of the two pushouts are limit diagrams.
We also use the two point selections themselves as functors in `Cat∞`.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.OriginalModelSmallColimits
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalModelSmallLimits

noncomputable section

open OriginalModelSmallColimits (Point Two leg movingSpan movingSpan_leg_ne)
open KanQuillenConeMappingTests (injective movingLimit precompositionTest preLeg preLeg_ne pre)
open BifibrantSmallFullHomTests (left preBifibrant localPresentable smallGenerators)

attribute [local instance] nativeKanOrdinaryEnrichment nativeKanModel localPresentable smallGenerators

private abbrev diagram (b : Bool) := bifibrantDiagramNerve
  (pointwiseBifibrantDiagram ((movingSpan b).op ⋙ pre)
    (fun i ↦ preBifibrant ((movingSpan b).obj i.unop)))

/-- The maps on the right legs differ. Each *specified* cone restricts to
its original diagram, and is a limit without a recognition hypothesis. -/
theorem movingLimits : preLeg false ≠ preLeg true ∧ ∀ b,
    simplicialLeftConeDiagram.app _ ≫ bifibrantConeNerve (left b) = diagram b ∧
      IsLimitDiagram (bifibrantConeNerve (left b)) := by
  refine ⟨preLeg_ne, fun b ↦ ⟨bifibrantConeNerve_base (left b), ?_⟩⟩
  exact injectiveLimitNerveTest isSimplicialModelCategory_kanQuillen _ _ kanBoundary_rlp
    modelCategoryQuillen.fibrations_eq.symm WalkingSpanᵒᵖ _ (injective b)
    (fun i ↦ preBifibrant ((movingSpan b).obj i.unop))
    (movingLimit b) (preBifibrant Two) (precompositionTest b)

/-- Apply the ordinary-index construction to the original map. -/
theorem movingOrdinary (b : Bool) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpanᵒᵖ)) ⟶
        modelBifibrantNerve SSet.{0},
      simplicialLeftConeDiagram.app _ ≫ q = diagram b ∧ IsLimitDiagram q :=
  exists_ordinary_limitDiagram isSimplicialModelCategory_kanQuillen _ _ kanBoundary_rlp
    modelCategoryQuillen.fibrations_eq.symm WalkingSpanᵒᵖ (diagram b)

/-- The general small-diagram construction has the same restriction. -/
theorem movingSmall (b : Bool) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpanᵒᵖ)) ⟶
        modelBifibrantNerve SSet.{0},
      simplicialLeftConeDiagram.app _ ≫ q = diagram b ∧ IsLimitDiagram q := by
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpanᵒᵖ)) :=
    fun d ↦ small_of_injective (ULift.down_injective : Function.Injective
      (ULift.down : ULift.{1} ((nerve WalkingSpanᵒᵖ).obj d) → (nerve WalkingSpanᵒᵖ).obj d))
  exact exists_small_limitDiagram isSimplicialModelCategory_kanQuillen _ _ kanBoundary_rlp
    modelCategoryQuillen.fibrations_eq.symm (diagram b)

private def selection (b : Bool) : Δ[1] ⟶ catInfinity.{0} :=
  ((catInfinity.edgeEquiv ⟨Point, inferInstance⟩ ⟨Two, inferInstance⟩).symm (leg b)).val

/-- Distinct point selections as actual edges of `Cat∞`, with limit cones
on both supplied simplicial maps. -/
theorem movingCatInfinity : selection false ≠ selection true ∧ ∀ b,
    ∃ q : simplicialLeftCone Δ[1] ⟶ catInfinity.{0},
      simplicialLeftConeDiagram.app _ ≫ q = selection b ∧ IsLimitDiagram q := by
  constructor
  · intro h
    apply movingSpan_leg_ne
    change leg false = leg true
    exact (catInfinity.edgeEquiv ⟨Point, inferInstance⟩ ⟨Two, inferInstance⟩).symm.injective
      (Subtype.ext h)
  · intro b
    let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := by
      intro d
      let : Finite ((Δ[1] : SSet.{1}).obj d) := Finite.of_injective _ stdSimplex.objEquiv.injective
      infer_instance
    exact exists_small_limitDiagram_catInfinity (selection b)

end

end HigherToposTheory.Examples.OriginalModelSmallLimits
