module

public import HigherToposTheory.Chapter3.EnrichedModel.KanInvertibility

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter4.FilteredGeometricColimits

/-!
# Simplicial sets are an excellent model category

[HTT Example A.3.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=881), April
2017, printed p. 863. The model structure is the one of Kan and Quillen and the monoidal
structure is the product.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet

universe u

namespace HigherToposTheory.EnrichedModel

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

/-- Weak homotopy equivalences are stable under filtered colimits. -/
theorem isStableUnderFilteredColimits_weakEquivalences_kan :
    (weakEquivalences SSet.{u}).IsStableUnderFilteredColimits.{u, u} where
  isStableUnderColimitsOfShape J _ _ := by
    refine ⟨fun X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ ↦ ?_⟩
    have h : colimMap f = ((colimit.isColimit X₁).coconePointUniqueUpToIso h₁).hom ≫ φ ≫
        ((colimit.isColimit X₂).coconePointUniqueUpToIso h₂).inv := by
      refine colimit.hom_ext fun j ↦ ?_
      have h₃ := (colimit.isColimit X₁).comp_coconePointUniqueUpToIso_hom h₁ j
      have h₄ := (colimit.isColimit X₂).comp_coconePointUniqueUpToIso_inv h₂ j
      change colimit.ι X₁ j ≫ _ = _ at h₃
      change _ = colimit.ι X₂ j at h₄
      rw [ι_colimMap, reassoc_of% h₃, reassoc_of% (hφ j), h₄]
    have hc := simplicialGeometricWeakEquivalences_colimMap_of_isFiltered f hf
    rw [h] at hc
    change weakEquivalences SSet.{u} _ at hc
    exact ((weakEquivalences SSet.{u}).cancel_right_of_respectsIso _ _).1
      (((weakEquivalences SSet.{u}).cancel_left_of_respectsIso _ _).1 hc)

/-- Products of monomorphisms are monomorphisms. -/
theorem isStableUnderProductsOfShape_monomorphisms {C : Type*} [Category* C] (K : Type*) :
    (monomorphisms C).IsStableUnderProductsOfShape K where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    refine ⟨fun a b hab ↦ h₁.hom_ext fun j ↦ ?_⟩
    have : Mono (f.app j) := hf j
    rw [← cancel_mono (f.app j), Category.assoc, Category.assoc, ← hφ, reassoc_of% hab]

/-- **HTT Example A.3.2.18** (Dwyer–Kan). Simplicial sets with the Kan–Quillen model
structure and the product are an excellent model category. -/
theorem isExcellentModelCategory_kan : IsExcellentModelCategory SSet.{u} where
  isLocallyPresentable := KanModelStructure.combinatorial.1
  exists_cofibrationGenerators :=
    ⟨_, KanModelStructure.combinatorial.2.1, KanModelStructure.combinatorial.2.2.2.1⟩
  exists_trivialCofibrationGenerators :=
    ⟨_, KanModelStructure.combinatorial.2.2.1, KanModelStructure.combinatorial.2.2.2.2⟩
  monomorphisms_le_cofibrations := SSet.modelCategoryQuillen.cofibrations_eq.ge
  cofibrations_isStableUnderProducts K := by
    rw [SSet.modelCategoryQuillen.cofibrations_eq]
    exact isStableUnderProductsOfShape_monomorphisms K
  weakEquivalences_isStableUnderFilteredColimits :=
    isStableUnderFilteredColimits_weakEquivalences_kan
  isLeftQuillenBifunctor_tensor :=
    ⟨kanQuillen_cartesian_monoidal_model.2.1, kanQuillen_cartesian_monoidal_model.2.2.1,
      fun _ _ _ _ _ _ P ↦ kanQuillen_cartesian_pushoutProduct P⟩
  allCofibrant X := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  invertibility := ⟨isMonoidal_weakEquivalences_kan, _, _, invertibilityHypothesis_kan⟩

end HigherToposTheory.EnrichedModel
