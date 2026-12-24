module

import HigherToposTheory

/-!
Public import and non-vacuity regression tests for
`HigherToposTheory.Chapter1.TopologicalIntervalResolution` (HTT Remark 1.2.7.1).

Exercises the exported CGWH-enriched `TopologicalCategory.{0, 0}` objects, compact Hausdorff
interval hom spaces, product universal property, right-class lifting tests, and disappearance
of strict enriched natural transformations through `import HigherToposTheory` alone.
-/

open CategoryTheory CategoryTheory.Limits HigherToposTheory
open HigherToposTheory.TopologicalCategory
open HigherToposTheory.TopologicalCategory.IntervalResolution
open scoped unitInterval

noncomputable section

-- Genuine compact Hausdorff interval long hom space with distinct endpoints 0, 1 and midpoint 1/2.
example :
    longHomHomeo (composePoints (C := intervalResolution) lowerEdge eastEdge) = 0 ∧
      longHomHomeo (composePoints (C := intervalResolution) westEdge upperEdge) = 1 ∧
      IntervalResolution.midpoint ≠ composePoints (C := intervalResolution) lowerEdge eastEdge ∧
      IntervalResolution.midpoint ≠ composePoints (C := intervalResolution) westEdge upperEdge :=
  ⟨longHomHomeo_lowerEast, longHomHomeo_westUpper,
    midpoint_distinct_and_same_fiber.1, midpoint_distinct_and_same_fiber.2.1⟩

-- Empty reverse hom spaces in both resolution and square.
example :
    IsEmpty (homSpace (C := intervalResolution) ⟨v10⟩ ⟨v00⟩) ∧
      IsEmpty (homSpace (C := commutingSquare) ⟨v10⟩ ⟨v00⟩) :=
  ⟨isEmpty_resolutionHom_reverse, isEmpty_squareHom_reverse⟩

-- Explicit path connects the two composites in the long hom space.
example :
    commutingPath 0 = composePoints (C := intervalResolution) lowerEdge eastEdge ∧
      commutingPath 1 = composePoints (C := intervalResolution) westEdge upperEdge :=
  ⟨commutingPath.source, commutingPath.target⟩

-- Product projections evaluate to the expected walking-arrow endpoints.
example :
    fst.obj ⟨v10⟩ = .target ∧ snd.obj ⟨v10⟩ = .source ∧
      fst.obj ⟨v01⟩ = .source ∧ snd.obj ⟨v01⟩ = .target :=
  ⟨fst_obj ⟨v10⟩, snd_obj ⟨v10⟩, fst_obj ⟨v01⟩, snd_obj ⟨v01⟩⟩

-- Both right-class obstructions and strict natural transformation non-surjectivity are usable
-- directly from `import HigherToposTheory`.
example :
    TopologicalCategory.IsGeometricEquivalence projection ∧
      (ObjectLLP acyclicSerreRight walkingArrow ∧ ¬ ObjectLLP acyclicSerreRight commutingSquare) ∧
      (ObjectLLP quillenTrivialFibrations walkingArrow ∧
        ¬ ObjectLLP quillenTrivialFibrations commutingSquare) ∧
      IsEmpty (EnrichedFunctorCategory.of lower ⟶ EnrichedFunctorCategory.of upper) :=
  ⟨projection_isGeometricEquivalence,
    acyclicSerreRight_product_obstruction,
    quillen_product_obstruction,
    noStrictTransformation⟩

end
