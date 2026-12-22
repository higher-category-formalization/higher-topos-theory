module

import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceGeometricMorphism

/-!
The module on classifying ∞-topoi for sections gives the names of the universal property, and the
universal property of an iterated slice is found without further imports.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsInverseImageFunctor, ``inverseImageFunctors, ``inverseImageRestriction,
    ``inverseImageEvaluation, ``inverseImagePointedEvaluation, ``sectionClassifyingSquare,
    ``IsClassifyingToposForSections, ``isJoyalHomotopyPullback_sectionClassifyingSquare_iff,
    ``sliceUnitSection, ``isClassifyingToposForSections_slice,
    ``exists_isClassifyingToposForSections, ``exists_leftFibration_inverseImageRestriction_slice,
    ``exists_inverseImageFunctor_slice_iff]

-- A classifying ∞-topos for the sections of an object of a slice.
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (y : X _⦋0⦌)
    (z : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    ∃ (Y : SSet.{u + 1}) (ρ : GeometricMorphism.{u, u + 1} Y
        (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))) (o : Y _⦋0⦌)
      (α : Edge o (ρ.inverseImage.app (Opposite.op ⦋0⦌) z))
      (ho : LeanFormalizations.Quasicategories.IsFinal Y o),
      IsClassifyingToposForSections ρ α ho := by
  obtain ⟨π, -⟩ := hX.exists_geometricMorphism_slice y
  obtain ⟨ρ, α, ho, -, h⟩ := exists_isClassifyingToposForSections π.sourceTopos z
  exact ⟨_, ρ, _, α, ho, h⟩
