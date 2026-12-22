module

import HigherToposTheory.Chapter6.SlicePushouts
import HigherToposTheory.Chapter6.SliceGeometricMorphism

/-!
The module on base change of slices gives the names on étale composites and on mapping spaces
between slices, without further imports. The two mapping space formulas apply to the slices of an
arbitrary ∞-topos.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsSlicewiseEquivalence, ``IsSlicewiseEquivalence.comp_iff, ``IsEtaleInverseImage.comp,
    ``isEtaleInverseImage_iff_exists_slicewiseEquivalence, ``IsEtaleInverseImage.of_areHomotopic,
    ``IsEtaleInverseImage.of_comp, ``GeometricMorphism.isEtale_iff_of_comp,
    ``GeometricMorphism.isEtale_iff_of_comp_pushforward, ``GeometricMorphism.isEtale_comp_iff,
    ``IsQuasicategoryLeftAdjoint.exists_mappingSpace_equivalence,
    ``IsLeftFibration.isPullback_equivalenceCoreMap,
    ``IsLeftFibration.fibration_equivalenceCoreMap, ``inverseImageCore,
    ``inverseImageCoreRestriction, ``inverseImageCoreVertex, ``kanComplex_inverseImageCore,
    ``exists_fibration_inverseImageCoreRestriction_slice,
    ``exists_mappingSpace_equivalence_slice_slice, ``exists_inverseImageFunctor_slice_slice_iff,
    ``isEtaleInverseImage_slice_slice, ``exists_isPullback_sectionPairs,
    ``exists_equivalence_pullback_inverseImageCore_slice]

-- An arrow `V ⟶ U` gives an étale inverse image functor between the slices.
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {U V : X _⦋0⦌} (a : Edge V U) :
    ∃ F : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
        simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X),
      IsEtaleInverseImage F := by
  have := hX.quasicategory_ambient
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice U
  obtain ⟨ρ, hρ, -⟩ := hX.exists_geometricMorphism_slice V
  obtain ⟨F, hF, h⟩ := (exists_inverseImageFunctor_slice_slice_iff π hπ ρ hρ).2 ⟨a⟩
  exact ⟨F, isEtaleInverseImage_slice_slice π hπ ρ hρ hF h⟩
