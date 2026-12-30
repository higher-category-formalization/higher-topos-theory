module

import all Examples.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter7.GeometricMorphismImagePresentable

/-!
# The image of the constant diagrams in the ∞-topos of arrows

Let `𝒮^{Δ¹}` be the ∞-topos of arrows of spaces, and let `f : 𝒮^{Δ¹} ⟶ 𝒮` be the geometric morphism
whose inverse image sends a space `K` to the arrow `id : K ⟶ K`. The inverse image is fully
faithful, so its essential image is the image of `f`. It does not contain the arrow `∅ ⟶ *`.

1. This full subcategory is presentable. So the theorem applies to an image which is not everything.
2. There are a regular cardinal `τ` and a small family of `τ`-compact objects of `𝒮^{Δ¹}` such that
   every arrow `id : K ⟶ K` is a `τ`-filtered colimit of members of the family, and the arrow
   `∅ ⟶ *` is not.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.Examples.AlgebraicGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.GeometricMorphismImagePresentable

/-- The full subcategory of the ∞-category of arrows of spaces on the essential image of the
constant diagrams is presentable. It does not contain the arrow `∅ ⟶ *`. -/
theorem isPresentableQuasicategory_constantArrows :
    IsPresentableQuasicategory.{u, u + 1}
        (essentialImageSubcategory constant.{u} : SSet.{u + 1}) ∧
      emptyToPoint.{u} ∉ (essentialImageSubcategory constant.{u}).obj (op ⦋0⦌) := by
  obtain ⟨π, hπ, -⟩ := exists_not_isAlgebraic.{u}
  have h : π.imageObjects = essentialImageProperty constant :=
    (π.imageObjects_eq_of_isFullyFaithful (hπ ▸ isFullyFaithful_constant)).trans (hπ ▸ rfl)
  have key := π.isPresentableQuasicategory_image
  rw [GeometricMorphism.image, h] at key
  exact ⟨key, fun hmem ↦ not_essentialImageProperty_emptyToPoint
    ((mem_fullSubcategory_obj_zero _ _).1 hmem)⟩

/-- A small family of `τ`-compact arrows whose `τ`-filtered colimits contain every constant diagram,
but not the arrow `∅ ⟶ *`. -/
theorem exists_compactGenerators_constantArrows :
    ∃ (τ : Cardinal.{u}) (B : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} B)
      (g : B ⟶ Diagrams.{u} 1),
      (∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ (g.app (op ⦋0⦌) b)) ∧
        (∀ K : (Diagrams.{u} 0) _⦋0⦌, kappaFilteredColimitObjects.{u} g τ
          (HomotopyCategory.mk (constant.app (op ⦋0⦌) K))) ∧
          ¬ kappaFilteredColimitObjects.{u} g τ (HomotopyCategory.mk emptyToPoint) := by
  obtain ⟨π, hπ, -⟩ := exists_not_isAlgebraic.{u}
  obtain ⟨τ, -, B, -, hB, g, -, hg, h⟩ := π.exists_imageObjects_eq_kappaFilteredColimitObjects
  refine ⟨τ, B, hB, g, hg, ?_⟩
  rw [← h, π.imageObjects_eq_of_isFullyFaithful (hπ ▸ isFullyFaithful_constant), hπ]
  exact ⟨fun K ↦ ⟨HomotopyCategory.mk K, ⟨Iso.refl _⟩⟩,
    not_essentialImageProperty_emptyToPoint⟩

end HigherToposTheory.Examples.GeometricMorphismImagePresentable
