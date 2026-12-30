module

import HigherToposTheory.Chapter4.BifibrantSmallFullHomTests
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import all Examples.OriginalModelSmallColimits
import all Examples.KanQuillenConeMappingTests

/-!
Test both native criteria in the actual small full subcategories on the
vertices of the moving pushout and its precomposition cone in Kan–Quillen.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.BifibrantSmallFullHomTests

noncomputable section

open HigherToposTheory.Examples.OriginalModelSmallColimits (Two movingSpan movingSpan_pointwise_bifibrant movingSpan_projectiveCofibrant)
open KanQuillenConeMappingTests
open StrictEnrichedCocone

attribute [local instance] nativeKanOrdinaryEnrichment nativeKanModel

local instance localPresentable : IsLocallyPresentable.{0} SSet.{0} := kanLocallyPresentable
local instance smallGenerators : IsSmall.{0} modelCategoryQuillen.I.{0} := isSmall_ofHoms _

local instance presheafTerminal (D : SmallSimplicialCategory.{0}) : HasTerminal (Presheaves D) :=
  hasTerminal_nativePresheaves D

private theorem pushoutApex (b : Bool) :
    IsCofibrant (movingPushout b).pt ∧ IsFibrant (movingPushout b).pt :=
  ⟨kanIsCofibrant _, inferInstanceAs (IsFibrant Two)⟩

private abbrev right (b : Bool) := pointwiseBifibrantCocone (movingSpan_pointwise_bifibrant b)
  (movingPushout b) (pushoutApex b)

private def rightVertices (b : Bool) := Set.range ((bifibrantCoconeNerve (right b)).app (op ⦋0⦌))

private instance rightSmall (b : Bool) : Small.{0} (rightVertices b) := by
  let := small_vertices_of_uliftIso (uliftRightConeIso.{0,1} (nerve WalkingSpan))
  exact small_range ((bifibrantCoconeNerve (right b)).app (op ⦋0⦌))

/-- The lifted cocone passes the native criterion for both point selections. -/
theorem movingColimit (b : Bool) :
    (ordinaryStrictCocone (bifibrantSmallFullCocone (right b) (rightVertices b)
      (Set.Subset.refl _))).ExhibitsHomotopyColimit :=
  bifibrantSmallFullCocone_exhibitsHomotopyColimit (movingSpan_pointwise_bifibrant b)
    (rightVertices b) isSimplicialModelCategory_kanQuillen _ _ kanBoundary_rlp
    modelCategoryQuillen.fibrations_eq.symm (movingSpan_projectiveCofibrant b)
    (movingPushout b) (pushoutApex b) (comparison b) (Set.Subset.refl _)

private theorem preBifibrant (X : SSet.{0}) :
    IsCofibrant (pre.obj (op X)) ∧ IsFibrant (pre.obj (op X)) := by
  obtain ⟨T, hT⟩ := isSimplicialModelCategory_kanQuillen.{0}
  let := kanIsCofibrant X
  exact ⟨kanIsCofibrant _, (T.enrichedModelTensors hT).hom_isFibrant (X := X) (Y := Two)⟩

private abbrev left (b : Bool) := pointwiseBifibrantCone
  (fun i ↦ preBifibrant ((movingSpan b).obj i.unop)) (movingLimit b) (preBifibrant Two)

private def leftVertices (b : Bool) := Set.range ((bifibrantConeNerve (left b)).app (op ⦋0⦌))

private instance leftSmall (b : Bool) : Small.{0} (leftVertices b) := by
  let := small_vertices_of_uliftIso (uliftLeftConeIso.{0,1} (nerve WalkingSpanᵒᵖ))
  exact small_range ((bifibrantConeNerve (left b)).app (op ⦋0⦌))

/-- The actual Hom cone of that pushout passes the dual native criterion. -/
theorem movingLimitTest (b : Bool) :
    (ordinaryStrictCone (bifibrantSmallFullCone (left b) (leftVertices b)
      (Set.Subset.refl _))).ExhibitsHomotopyLimit :=
  bifibrantSmallFullCone_exhibitsHomotopyLimit (fun i ↦ preBifibrant ((movingSpan b).obj i.unop))
    (leftVertices b) isSimplicialModelCategory_kanQuillen _ _ kanBoundary_rlp
    modelCategoryQuillen.fibrations_eq.symm (injective b) (movingLimit b) (preBifibrant Two)
    (precompositionTest b) (Set.Subset.refl _)

/-- The input span and the Hom cone used for the two tests have moving legs. -/
theorem movingLegs : (movingSpan false).map WalkingSpan.Hom.fst ≠
    (movingSpan true).map WalkingSpan.Hom.fst ∧ preLeg false ≠ preLeg true :=
  ⟨OriginalModelSmallColimits.movingSpan_leg_ne, preLeg_ne⟩

end

end HigherToposTheory.Examples.BifibrantSmallFullHomTests
