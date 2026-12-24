module

import all Examples.AlgebraicGeometricMorphisms
import all HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter7.GeometricMorphismImageTopos

/-!
# The two factors of a geometric morphism

Let `𝒮^{Δ¹}` be the ∞-topos of arrows of spaces, and let `π : 𝒮^{Δ¹} ⟶ 𝒮` be the geometric morphism
whose inverse image sends a space `K` to the arrow `id : K ⟶ K`.

1. The full subcategory `Y` of `𝒮^{Δ¹}` on the arrows equivalent to such an arrow is an ∞-topos. It
   does not contain the arrow `∅ ⟶ *`.
2. `π` factors as `𝒮^{Δ¹} ⟶ Y ⟶ 𝒮`. The inverse image of the first factor is fully faithful but not
   essentially surjective, so this factor is not algebraic. The inverse image of the second factor
   is an equivalence.
3. Let `S` be the discrete space with two points, and let `ρ : 𝒮_{/S} ⟶ 𝒮` be the étale geometric
   morphism with the inverse image `K ↦ K × S`. Here the inverse image of the first factor is an
   equivalence, and the inverse image of the second factor is not essentially surjective.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.Examples.AlgebraicGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.GeometricMorphismImageTopos

/-- The arrows of spaces equivalent to `id : K ⟶ K` for some `K` form an ∞-topos. The arrow `∅ ⟶ *`
is not one of them. -/
theorem isInfinityTopos_constantArrows :
    IsInfinityTopos.{u, u + 1} (essentialImageSubcategory constant.{u} : SSet.{u + 1}) ∧
      emptyToPoint.{u} ∉ (essentialImageSubcategory constant.{u}).obj (op ⦋0⦌) := by
  obtain ⟨π, hπ, -⟩ := exists_not_isAlgebraic.{u}
  have h : π.imageObjects = essentialImageProperty constant :=
    (π.imageObjects_eq_of_isFullyFaithful (hπ ▸ isFullyFaithful_constant)).trans (hπ ▸ rfl)
  have key := π.image_isInfinityTopos
  rw [GeometricMorphism.image, h] at key
  exact ⟨key, fun hmem ↦ not_essentialImageProperty_emptyToPoint
    ((mem_fullSubcategory_obj_zero _ _).1 hmem)⟩

/-- The factorization of the geometric morphism `𝒮^{Δ¹} ⟶ 𝒮` with the inverse image
`K ↦ (id : K ⟶ K)`. The first factor is not algebraic, and the inverse image of the second factor is
an equivalence. -/
theorem exists_factorization_constant :
    ∃ (Y : SSet.{u + 1}) (g : GeometricMorphism.{u, u + 1} (Diagrams.{u} 1) Y)
      (h : GeometricMorphism.{u, u + 1} Y (Diagrams 0)), (g.comp h).inverseImage = constant ∧
        SimplicialMap.IsFullyFaithful g.inverseImage ∧ ¬ g.IsAlgebraic ∧
          categoricalEquivalences h.inverseImage := by
  obtain ⟨π, hπ, hπ'⟩ := exists_not_isAlgebraic.{u}
  obtain ⟨g, h, hg, hh, hgh, -, hff, hh'⟩ := π.exists_factorization
  have := π.sourceTopos.quasicategory_ambient
  have := π.targetTopos.quasicategory_ambient
  have := π.quasicategory_image
  have hff' : SimplicialMap.IsFullyFaithful h.inverseImage :=
    isFullyFaithful_of_comp_isFullyFaithful hff
      ((congrArg SimplicialMap.IsFullyFaithful (hgh.trans hπ)).mpr isFullyFaithful_constant)
  have hE := (h.isAlgebraic_iff_categoricalEquivalences hff').1 hh'
  refine ⟨_, g, h, hgh.trans hπ, hff, fun halg ↦ not_essSurj_constant ?_, hE⟩
  have hgE := (g.isAlgebraic_iff_categoricalEquivalences hff).1 halg
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences.comp_mem _ _ hE hgE)).isEquivalence_mapHomotopyCategory
  exact (hgh.trans hπ) ▸ this.essSurj

/-- The factorization of the étale geometric morphism `𝒮_{/S} ⟶ 𝒮`, where `S` is the discrete space
with two points. The inverse image of the first factor is an equivalence, and the inverse image of
the second factor is not essentially surjective. -/
theorem exists_factorization_slice :
    ∃ (Y : SSet.{u + 1}) (g : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const AlgebraicGeometricMorphisms.twoPoints :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) Y)
      (h : GeometricMorphism.{u, u + 1} Y spaces.{u}),
        categoricalEquivalences g.inverseImage ∧ h.IsAlgebraic ∧
          ¬ (mapHomotopyCategory h.inverseImage).EssSurj := by
  obtain ⟨π, h⟩ := exists_isAlgebraic_not_essSurj.{u}
  obtain ⟨hπ, hπ'⟩ : π.IsAlgebraic ∧ ¬ (mapHomotopyCategory π.inverseImage).EssSurj := by tauto
  obtain ⟨g, h, hg, -, hgh, -, hff, hh⟩ := π.exists_factorization
  have := π.sourceTopos.quasicategory_ambient
  have hgE : categoricalEquivalences g.inverseImage := by
    refine (g.isAlgebraic_iff_categoricalEquivalences hff).1 (g.isAlgebraic_iff.2 fun x ↦ ?_)
    have hx := π.isAlgebraic_iff.1 hπ x
    let y : (π.image : SSet.{u + 1}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
    have hy : g.inverseImage.app (op ⦋0⦌) y = x := hg ▸ rfl
    exact hy ▸ g.imageObjects_inverseImage y
  refine ⟨_, g, h, hgE, hh, fun hS ↦ hπ' ?_⟩
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    hgE).isEquivalence_mapHomotopyCategory
  rw [← hgh]
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, ⟨i⟩⟩ := this.essSurj.mem_essImage x
  obtain ⟨z, ⟨j⟩⟩ := hS.mem_essImage y
  induction z using HomotopyCategory.rec with | mk z => ?_
  exact ⟨HomotopyCategory.mk z, ⟨(mapHomotopyCategory g.inverseImage).mapIso j ≪≫ i⟩⟩

end HigherToposTheory.Examples.GeometricMorphismImageTopos
