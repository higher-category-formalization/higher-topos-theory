module

import HigherToposTheory.Chapter4.OriginalModelOppositeLimits
import all HigherToposTheory.Chapter4.BifibrantSmallFullCones
import all HigherToposTheory.Chapter4.BifibrantSmallFullCocones
import all HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all Examples.BifibrantSmallFullHomTests
import all Examples.KanQuillenConeMappingTests
import all Examples.OriginalModelSmallColimits

/-!
# The opposite cocones of two moving Kan–Quillen limits

Read the point of the opposite enriched Hom back in the original model.
The two precomposition legs are still distinct after shrinking the vertex
set and passing to opposites. The native test is unconditional.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalModelOppositeLimits

noncomputable section

open HigherToposTheory.Examples.OriginalModelSmallColimits (Two movingSpan)
open KanQuillenConeMappingTests (injective movingLimit precompositionTest preLeg preLeg_ne)
open BifibrantSmallFullHomTests (left leftVertices leftSmall preBifibrant localPresentable smallGenerators)

attribute [local instance] nativeKanOrdinaryEnrichment nativeKanModel leftSmall localPresentable smallGenerators

private abbrev lifted (b : Bool) := bifibrantSmallFullCone (left b) (leftVertices b) (Set.Subset.refl _)

private abbrev cocone (b : Bool) := (ordinaryStrictCone (lifted b)).opposite

-- Package the varying target Hom space together with its point.
private def oppositeLeg (b : Bool) : Σ X : SSet.{0}, 𝟙_ SSet.{0} ⟶ X :=
  ⟨_, (cocone b).leg (op (show DiscreteSimplicialIndex WalkingSpanᵒᵖ from op WalkingSpan.right))⟩

/-- Even after passing to the opposite of the small full lift, this is the
precomposition map on the original right leg of the pushout cocone. -/
theorem oppositeLeg_eq (b : Bool) : oppositeLeg b = ⟨_, eHomEquiv SSet.{0} (preLeg b)⟩ := by
  have he := congrArg (fun E ↦ (⟨_, eHomEquiv SSet.{0}
    (E.map (Join.edge (ULift.up (0 : Fin 1)) (op WalkingSpan.right)))⟩ :
      Σ X : SSet.{0}, 𝟙_ SSet.{0} ⟶ X))
    (smallFullCone_extension (left b) (leftVertices b) (Set.Subset.refl _))
  rw [Functor.comp_map, inclusion_map] at he
  exact he

/-- The opposite cocone legs detect the original choice of point. -/
theorem oppositeLeg_ne : oppositeLeg false ≠ oppositeLeg true := by
  rw [oppositeLeg_eq, oppositeLeg_eq]
  intro h
  exact preLeg_ne ((eHomEquiv SSet.{0}).injective (eq_of_heq (Sigma.mk.inj h).2))

/-- This is the actual opposite cocone's native presheaf test, without
assuming any coherent-nerve recognition result. -/
theorem oppositeTest (b : Bool) :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{0} (DiscreteSimplicialIndex WalkingSpanᵒᵖ)ᵒᵖ)) :=
        hasTerminal_nativePresheaves _
    (cocone b).ExhibitsHomotopyColimit :=
  BifibrantSmallFullHomTests.movingLimitTest b

/-- Only the forward implication for cocones is assumed here. -/
theorem movingLimit_of_forwardCoconeRecognition
    (recognize : ∀ {J D : Type} [SmallCategory J] [SimplicialCategory J]
      [SmallCategory D] [SimplicialCategory D] {G : EnrichedFunctor SSet.{0} J D},
      (∀ x y : D, (x ⟶[SSet.{0}] y).KanComplex) → (d : StrictEnrichedCocone G) →
      (∀ x y : J, (x ⟶[SSet.{0}] y).KanComplex) →
      letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{0} J)) :=
        hasTerminal_nativePresheaves _
      d.ExhibitsHomotopyColimit → IsColimitDiagram d.nerve) :
    oppositeLeg false ≠ oppositeLeg true ∧ ∀ b, IsLimitDiagram (bifibrantConeNerve (left b)) := by
  refine ⟨oppositeLeg_ne, fun b ↦ ?_⟩
  exact OriginalModelSmallColimits.injectiveLimitNerveTest_of_forwardCoconeRecognition recognize
    isSimplicialModelCategory_kanQuillen _ _ kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm
    WalkingSpanᵒᵖ _ (injective b) (fun i ↦ preBifibrant ((movingSpan b).obj i.unop))
    (movingLimit b) (preBifibrant Two) (precompositionTest b)

end

end HigherToposTheory.Examples.OriginalModelOppositeLimits
