module

import HigherToposTheory.Chapter7.IntrinsicToposShape

/-!
# Narrow-import public API and downstream derivation tests for `IntrinsicToposShape`

Verifies that importing *only* `HigherToposTheory.Chapter7.IntrinsicToposShape` exposes the full
choice-free API for **HTT Definition 7.1.6.3**, `@[expose]` definitional unfoldings across the
module boundary, and multi-step downstream derivations in independent universe variables.
-/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.IntrinsicToposShapeImports

/-- Complete public export inventory of `HigherToposTheory.Chapter7.IntrinsicToposShape`
(HTT Definition 7.1.6.3), matching `tests/PublicAPI/Chapter7/IntrinsicToposShape.lean` 1-to-1. -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.IsInfinityTopos.toSpacesGeometricMorphism
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_toSpacesGeometricMorphism_inverseImage
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_toSpacesGeometricMorphism_pushforward
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_toSpacesGeometricMorphism_of_isInverseImageFunctor
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_toSpacesGeometricMorphism_of_leftAdjoint
  , ``HigherToposTheory.IsInfinityTopos.shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.isProSpace_shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.isLeftExact_shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.isAccessibleFunctor_shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShape
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShape_eq_proVertex
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShapeIso
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShapeIso_toSpacesGeometricMorphism
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShapeIso_trans_shapeIso
  , ``HigherToposTheory.IsInfinityTopos.exists_proSpace_iso_forall_geometricMorphism
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap
  , ``HigherToposTheory.ToposShape.intrinsicShapeIso_hom_comp_shapeMap
  , ``HigherToposTheory.ToposShape.intrinsicShapeIso_hom_comp_shapeMap_assoc
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_eq_comp_shapeMap
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_congr
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_congr_pushforward
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_id_of_areHomotopic
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_identityMorphism
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_comp
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_comp_assoc
  , ``HigherToposTheory.ToposShape.IsIntrinsicShapeEquivalence
  , ``HigherToposTheory.ToposShape.isIntrinsicShapeEquivalence_iff_isIso
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_iff_isShapeEquivalence
  , ``HigherToposTheory.ToposShape.isShapeEquivalence_iff_isIntrinsicShapeEquivalence
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_of_isShapeEquivalence
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_of_isFullyFaithful
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_of_categoricalEquivalences_inverseImage
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_of_categoricalEquivalences_pushforward
  , ``HigherToposTheory.ToposShape.intrinsicShapeIsoOfCategoricalEquivalence
  , ``HigherToposTheory.ToposShape.toposShape_identityMorphism_spaces
  , ``HigherToposTheory.ToposShape.spacesIntrinsicShapeIso
  , ``HigherToposTheory.ToposShape.isFinal_intrinsicShape_spaces
  , ``HigherToposTheory.ToposShape.hasTrivialShape_spaces
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_intrinsicShapeIso
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_intrinsicShapeIso_spaces
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_areHomotopic_shapeEndofunctor
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_isFullyFaithful_toSpacesGeometricMorphism
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_isIntrinsicShapeEquivalence_toSpacesGeometricMorphism
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_isFinal_intrinsicShape ]

theorem exportedDeclarations_length : exportedDeclarations.length = 45 := rfl

universe u₁ u₂ u₃

/-! ### `@[expose]` definitional transparency check across the narrow module boundary -/

example {X : SSet.{u₁ + 1}} (hX : IsInfinityTopos.{u₁, u₁ + 1} X) :
    hX.intrinsicShape = ToposShape.toposShape hX.toSpacesGeometricMorphism ∧
    hX.shapeEndofunctor =
      hX.toSpacesGeometricMorphism.inverseImage ≫ hX.toSpacesGeometricMorphism.pushforward :=
  ⟨rfl, rfl⟩

/-! ### Multi-step downstream derivations in independent universe variables -/

/-- **Multi-step derivation 1 (universe `u₁`: homotopy-commutative triangles of geometric morphisms
and comparison with arbitrary choices of geometric morphisms to `spaces`).**
Chains `intrinsicShapeMap_comp`, `intrinsicShapeMap_congr_pushforward`,
`intrinsicShapeIso_hom_comp_shapeMap`, `intrinsicShapeIso_trans_shapeIso`, and
`areHomotopic_shapeEndofunctor`. -/
theorem triangle_shape_compatibility
    {X Y Z : SSet.{u₁ + 1}}
    (hZ : IsInfinityTopos.{u₁, u₁ + 1} Z)
    (hY : IsInfinityTopos.{u₁, u₁ + 1} Y)
    (hX : IsInfinityTopos.{u₁, u₁ + 1} X)
    (g : GeometricMorphism.{u₁, u₁ + 1} Z Y)
    (f : GeometricMorphism.{u₁, u₁ + 1} Y X)
    (k : GeometricMorphism.{u₁, u₁ + 1} Z X)
    (hk : AreHomotopic (g.comp f).pushforward k.pushforward)
    (qX qX' : GeometricMorphism.{u₁, u₁ + 1} X spaces.{u₁})
    (qZ : GeometricMorphism.{u₁, u₁ + 1} Z spaces.{u₁}) :
    (hZ.intrinsicShapeIso qZ).hom ≫ shapeMap k qX' qZ =
      (intrinsicShapeMap hZ hY g ≫ intrinsicShapeMap hY hX f) ≫
        (hX.intrinsicShapeIso qX).hom ≫ (shapeIso qX qX').hom ∧
    AreHomotopic hX.shapeEndofunctor (qX'.inverseImage ≫ qX'.pushforward) := by
  have hTri : intrinsicShapeMap hZ hY g ≫ intrinsicShapeMap hY hX f = intrinsicShapeMap hZ hX k :=
    (intrinsicShapeMap_comp hZ hY hX g f).trans (intrinsicShapeMap_congr_pushforward hZ hX hk)
  have hCoh : (hX.intrinsicShapeIso qX).hom ≫ (shapeIso qX qX').hom =
      (hX.intrinsicShapeIso qX').hom := by
    rw [← Iso.trans_hom, hX.intrinsicShapeIso_trans_shapeIso qX qX']
  refine ⟨?_, hX.areHomotopic_shapeEndofunctor qX'⟩
  rw [hCoh, hTri, intrinsicShapeIso_hom_comp_shapeMap]

/-- **Multi-step derivation 2 (universe `u₂`: descent of trivial shape and finality in `Pro(𝒮)`
along a geometric morphism with fully faithful inverse image).**
Chains `isIso_intrinsicShapeMap_of_isFullyFaithful`, `hasTrivialShape_iff_intrinsicShapeIso_spaces`,
`isFinal_intrinsicShape_spaces`, `hasTrivialShape_iff_areHomotopic_shapeEndofunctor`, and
`hasTrivialShape_iff_isIntrinsicShapeEquivalence_toSpacesGeometricMorphism`. -/
theorem trivial_shape_of_fullyFaithful_target
    {X Y : SSet.{u₂ + 1}}
    (hY : IsInfinityTopos.{u₂, u₂ + 1} Y)
    (hX : IsInfinityTopos.{u₂, u₂ + 1} X)
    (f : GeometricMorphism.{u₂, u₂ + 1} Y X)
    (hf : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hTrivX : HasTrivialShape X) :
    HasTrivialShape Y ∧
    AreHomotopic hY.shapeEndofunctor (𝟙 spaces.{u₂}) ∧
    IsIntrinsicShapeEquivalence hY.toSpacesGeometricMorphism ∧
    IsFinal proSpaces.{u₂} hY.intrinsicShape := by
  have : IsIso (intrinsicShapeMap hY hX f) :=
    isIso_intrinsicShapeMap_of_isFullyFaithful hY hX f hf
  obtain ⟨eX⟩ := (hasTrivialShape_iff_intrinsicShapeIso_spaces hX).1 hTrivX
  let eYS : HomotopyCategory.mk hY.intrinsicShape ≅
      HomotopyCategory.mk isInfinityTopos_spaces.{u₂}.intrinsicShape :=
    asIso (intrinsicShapeMap hY hX f) ≪≫ eX
  have hTrivY : HasTrivialShape Y :=
    (hasTrivialShape_iff_intrinsicShapeIso_spaces hY).2 ⟨eYS⟩
  exact ⟨hTrivY,
    (hasTrivialShape_iff_areHomotopic_shapeEndofunctor hY).1 hTrivY,
    (hasTrivialShape_iff_isIntrinsicShapeEquivalence_toSpacesGeometricMorphism hY).1 hTrivY,
    (hasTrivialShape_iff_isFinal_intrinsicShape hY).1 hTrivY⟩

/-- **Multi-step derivation 3 (universe `u₃`: categorical equivalence invariance of non-trivial
shape and non-full-faithfulness of every inverse image functor out of `spaces`).**
Chains `intrinsicShapeIsoOfCategoricalEquivalence`, `hasTrivialShape_iff_intrinsicShapeIso`,
`spacesIntrinsicShapeIso`, `hasTrivialShape_iff_isFullyFaithful_toSpacesGeometricMorphism`, and
`areHomotopic_toSpacesGeometricMorphism_of_isInverseImageFunctor`. -/
theorem nontrivial_shape_invariance_of_categoricalEquivalence
    {X Y : SSet.{u₃ + 1}}
    (hY : IsInfinityTopos.{u₃, u₃ + 1} Y)
    (hX : IsInfinityTopos.{u₃, u₃ + 1} X)
    {e : Y ⟶ X} (he : categoricalEquivalences e)
    (hNonTrivX : ¬ HasTrivialShape X) :
    ¬ HasTrivialShape Y ∧
    IsEmpty (HomotopyCategory.mk hY.intrinsicShape ≅
      HomotopyCategory.mk isInfinityTopos_spaces.{u₃}.intrinsicShape) ∧
    ¬ SimplicialMap.IsFullyFaithful hY.toSpacesGeometricMorphism.inverseImage ∧
    ∀ f : spaces.{u₃} ⟶ Y, IsInverseImageFunctor f →
      AreHomotopic hY.toSpacesGeometricMorphism.inverseImage f := by
  let eYX := intrinsicShapeIsoOfCategoricalEquivalence hY hX he
  have hNonTrivY : ¬ HasTrivialShape Y := fun hTrivY ↦ by
    obtain ⟨eYId⟩ := (hasTrivialShape_iff_intrinsicShapeIso hY).1 hTrivY
    exact hNonTrivX ((hasTrivialShape_iff_intrinsicShapeIso hX).2 ⟨eYX.symm ≪≫ eYId⟩)
  have hEmpty : IsEmpty (HomotopyCategory.mk hY.intrinsicShape ≅
      HomotopyCategory.mk isInfinityTopos_spaces.{u₃}.intrinsicShape) :=
    ⟨fun eYS ↦ hNonTrivY ((hasTrivialShape_iff_intrinsicShapeIso hY).2
      ⟨eYS ≪≫ spacesIntrinsicShapeIso.{u₃}⟩)⟩
  have hNotFF : ¬ SimplicialMap.IsFullyFaithful hY.toSpacesGeometricMorphism.inverseImage :=
    fun hFF ↦ hNonTrivY
      ((hasTrivialShape_iff_isFullyFaithful_toSpacesGeometricMorphism hY).2 hFF)
  exact ⟨hNonTrivY, hEmpty, hNotFF,
    fun _ hf ↦ hY.areHomotopic_toSpacesGeometricMorphism_of_isInverseImageFunctor hf⟩

end HigherToposTheory.IntrinsicToposShapeImports
