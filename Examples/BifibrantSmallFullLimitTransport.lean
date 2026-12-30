module

import HigherToposTheory.Chapter4.BifibrantSmallFullLimitTransport
import all Examples.BifibrantSmallFullHomTests
import all Examples.KanQuillenConeMappingTests
import all Examples.OriginalModelSmallColimits
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
Apply the limit transport to the original moving Kan–Quillen Hom cone.
The comparison of universal properties needs no recognition hypothesis.
The last example records exactly where the strict enriched theorem enters.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.BifibrantSmallFullLimitTransport

noncomputable section

open HigherToposTheory.Examples.OriginalModelSmallColimits (Two movingSpan)
open KanQuillenConeMappingTests (injective movingLimit precompositionTest preLeg preLeg_ne)
open BifibrantSmallFullHomTests (left leftVertices leftSmall preBifibrant localPresentable smallGenerators)

attribute [local instance] nativeKanOrdinaryEnrichment nativeKanModel leftSmall localPresentable smallGenerators

private abbrev K := (SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpanᵒᵖ)
private abbrev N := modelBifibrantNerve.{0,1,0} SSet.{0}
private abbrev C (b : Bool) := fullSubcategory N (vertexObjectProperty (leftVertices b))

private def restriction (b : Bool) : simplicialLeftCone K ⟶ (C b : SSet.{1}) :=
  Subcomplex.lift (bifibrantConeNerve (left b))
    (range_le_fullSubcategory_of_vertices _ _ (fun z ↦ ⟨z, rfl⟩))

/-- The corestriction on the original index and the lifted strict cone
have the same limit property for both choices of leg. -/
theorem transport (b : Bool) : IsLimitDiagram (restriction b) ↔
    IsLimitDiagram (ordinaryStrictCone (bifibrantSmallFullCone (left b) (leftVertices b)
      (Set.Subset.refl _))).nerve :=
  isLimitDiagram_bifibrantSmallFullCone_iff (left b) (leftVertices b) (Set.Subset.refl _)
    (restriction b) (Subcomplex.lift_ι _ _)

/-- Only the small strict theorem is left as a premise; the diagrams,
model structure, comparison and the two distinct legs are concrete. -/
theorem movingLimit_of_strictConeRecognition
    (recognize : ∀ {J D : Type} [SmallCategory J] [SimplicialCategory J]
      [SmallCategory D] [SimplicialCategory D] {G : EnrichedFunctor SSet.{0} J D}
      (d : StrictEnrichedCone G), (∀ x y : J, (x ⟶[SSet.{0}] y).KanComplex) →
        (∀ x y : D, (x ⟶[SSet.{0}] y).KanComplex) →
        letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{0} Jᵒᵖ)) :=
          hasTerminal_nativePresheaves _
        IsLimitDiagram d.nerve ↔ d.ExhibitsHomotopyLimit) :
    preLeg false ≠ preLeg true ∧ ∀ b, IsLimitDiagram (bifibrantConeNerve (left b)) := by
  refine ⟨preLeg_ne, fun b ↦ ?_⟩
  exact OriginalModelSmallColimits.injectiveLimitNerveTest_of_strictConeRecognition
    isSimplicialModelCategory_kanQuillen _ _ kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm
    recognize WalkingSpanᵒᵖ _ (injective b) (fun i ↦ preBifibrant ((movingSpan b).obj i.unop))
    (movingLimit b) (preBifibrant Two) (precompositionTest b)

end

end HigherToposTheory.Examples.BifibrantSmallFullLimitTransport
