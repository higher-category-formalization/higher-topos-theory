module

import HigherToposTheory.Chapter7.FullyFaithfulInverseImageDimension

/-!
Import regression test: the bounds for geometric morphisms with fully faithful inverse image can be
used after importing only `HigherToposTheory.Chapter7.FullyFaithfulInverseImageDimension`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

variable {X Y Z : SSet.{u + 1}} {f : GeometricMorphism.{u, u + 1} X Y}
  {g : GeometricMorphism.{u, u + 1} Y Z}

/-- A bound for the homotopy dimension of `X` bounds the cohomological dimension of `Z`, for a
composite `X → Y → Z` of geometric morphisms with fully faithful inverse images. -/
example (hf : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hg : SimplicialMap.IsFullyFaithful g.inverseImage) {t : X _⦋0⦌} (ht : IsFinal X t)
    {t' : Z _⦋0⦌} (ht' : IsFinal Z t') {n : WithBot ℕ} (hn : HasHomotopyDimensionLE X t n) :
    HasCohomologicalDimensionLE Z t' n :=
  g.targetTopos.hasCohomologicalDimensionLE ht'
    (GeometricMorphism.hasHomotopyDimensionLE_of_isFullyFaithful
      (GeometricMorphism.isFullyFaithful_inverseImage_comp hf hg) ht ht' hn)

/-- An inverse image `f^* y` which is not `n`-connective shows that `y` is not `n`-connective. -/
example {n : WithBot (WithTop ℕ)} {y : Y _⦋0⦌}
    (h : ¬ IsNConnectiveObject n (f.inverseImage.app (op ⦋0⦌) y)) : ¬ IsNConnectiveObject n y :=
  fun hy ↦ h (f.isNConnectiveObject_inverseImage hy)

/-- The remaining public names. -/
example : List Lean.Name :=
  [``GeometricMorphism.hasCohomologicalDimensionLE_of_isFullyFaithful,
    ``GeometricMorphism.hypercompletion_eq_top_of_isFullyFaithful,
    ``GeometricMorphism.isAbelianEilenbergMacLaneObject_inverseImage,
    ``hasHomotopyDimensionLE_sheavesOfSpace_of_hasTrivialSheafShape_fibres,
    ``coveringDim_le_of_hasTrivialSheafShape_fibres]
