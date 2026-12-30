module

public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.ToposShape.PointInitiality

/-!
# The shape of the slice of spaces over a space

For a space `K`, the projection from the slice of spaces over `K` has inverse image
with both adjoints. The left adjoint to the resulting shape sends the point to `K`.
Consequently the shape is corepresented by `K`, as used in HTT Remark 7.1.6.15.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The slice ∞-topos `𝒮_{/K}` over a space `K : spaces.{u} _⦋0⦌`. -/
abbrev spaceSliceTopos (K : spaces.{u} _⦋0⦌) : SSet.{u + 1} :=
  simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})

/-- `𝒮_{/K}` is an ∞-topos (HTT Proposition 6.3.5.1(1)). -/
theorem isInfinityTopos_spaceSliceTopos (K : spaces.{u} _⦋0⦌) :
    IsInfinityTopos.{u, u + 1} (spaceSliceTopos K) :=
  isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{u} K

/-- The vertex of `RTop` representing the slice ∞-topos `𝒮_{/K}`. -/
@[expose] def spaceSliceVertex (K : spaces.{u} _⦋0⦌) : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  toposVertex (isInfinityTopos_spaceSliceTopos K)

/-- The canonical étale geometric morphism `π_K : 𝒮_{/K} ⟶ 𝒮` (HTT Proposition 6.3.5.1). -/
def spaceSliceMorphism (K : spaces.{u} _⦋0⦌) :
    GeometricMorphism.{u, u + 1} (spaceSliceTopos K) spaces.{u} :=
  (isInfinityTopos_spaces.{u}.exists_geometricMorphism_slice K).choose

/-- The slice projection `π_{K!} : 𝒮_{/K} ⟶ 𝒮` is left adjoint to the inverse image `π_K^*`. -/
theorem isQuasicategoryLeftAdjoint_spaceSliceProjection (K : spaces.{u} _⦋0⦌) :
    IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (spaceSliceMorphism K).inverseImage :=
  (isInfinityTopos_spaces.{u}.exists_geometricMorphism_slice K).choose_spec.1

/-- The inverse image `π_K^* : 𝒮 ⟶ 𝒮_{/K}` preserves small colimits. -/
theorem preservesSmallColimits_spaceSliceMorphism_inverseImage (K : spaces.{u} _⦋0⦌) :
    PresheafAmbient.PreservesSmallColimits.{u} (spaceSliceMorphism K).inverseImage :=
  (isInfinityTopos_spaces.{u}.exists_geometricMorphism_slice K).choose_spec.2

/-- The left adjoint `π_{K!} ∘ π_K^* : 𝒮 ⟶ 𝒮` to the shape functor `π_{K*} ∘ π_K^*` of `𝒮_{/K}`. -/
@[expose] def spaceSliceShapeLeftAdjoint (K : spaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  (spaceSliceMorphism K).inverseImage ≫
    simplicialOvercategoryProjection (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})

/-- The shape functor `π_{K*} ∘ π_K^*` of `𝒮_{/K}` has left adjoint `π_{K!} ∘ π_K^*`. -/
theorem isQuasicategoryLeftAdjoint_spaceSliceShape (K : spaces.{u} _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (spaceSliceShapeLeftAdjoint K)
      ((spaceSliceMorphism K).inverseImage ≫ (spaceSliceMorphism K).pushforward) :=
  isQuasicategoryLeftAdjoint_comp _ _ _ _
    (spaceSliceMorphism K).adjunction
    (isQuasicategoryLeftAdjoint_spaceSliceProjection K)

/-- `π_{K!}(π_K^*(pt))` is equivalent to `K` in `h𝒮`, because `π_K^*` is left exact and hence
sends the final space `pt` to the final object `id_K` of `𝒮_{/K}`. -/
theorem nonempty_spaceSliceShapeLeftAdjoint_point_iso (K : spaces.{u} _⦋0⦌) :
    Nonempty (HomotopyCategory.mk ((spaceSliceShapeLeftAdjoint K).app (op ⦋0⦌) pointSpace.{u}) ≅
      HomotopyCategory.mk K) := by
  let : (spaceSliceTopos K).Quasicategory := quasicategory_simplicialOvercategory _
  have hfin₁ : IsFinal (spaceSliceTopos K)
      ((spaceSliceMorphism K).inverseImage.app (op ⦋0⦌) pointSpace.{u}) :=
    (spaceSliceMorphism K).leftExact.isFinal_image isFinal_onePointSpace
  have hfin₂ : IsFinal (spaceSliceTopos K) (overcategoryVertex (Edge.id K)) :=
    isFinal_overcategoryVertex_id K
  obtain ⟨e⟩ := nonempty_iso_of_isFinal hfin₁ hfin₂
  let p := simplicialOvercategoryProjection (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  refine ⟨(mapHomotopyCategory p).mapIso e ≪≫ eqToIso ?_⟩
  rw [mapHomotopyCategory_obj_mk]
  exact congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex (Edge.id K))

/-- The shape functor of the slice of spaces over `K` is corepresented by `K`. -/
theorem isCorepresentedInSmallSpaces_spaceSliceShape (K : spaces.{u} _⦋0⦌) :
    IsCorepresentedInSmallSpaces K
      ((spaceSliceMorphism K).inverseImage ≫ (spaceSliceMorphism K).pushforward) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let shape := (spaceSliceMorphism K).inverseImage ≫ (spaceSliceMorphism K).pushforward
  obtain ⟨e⟩ := nonempty_spaceSliceShapeLeftAdjoint_point_iso K
  have hPoint := (areHomotopic_printedCovariantYonedaRestriction_point.{u}).symm.comp_left
    (U.map shape)
  have hAdj := IsQuasicategoryLeftAdjoint.areHomotopic_printedCovariantYonedaRestriction
    (isQuasicategoryLeftAdjoint_spaceSliceShape K) pointSpace.{u}
  unfold IsCorepresentedInSmallSpaces
  rw [U.map_id, Category.id_comp] at hPoint
  exact hPoint.trans (hAdj.symm.trans (areHomotopic_printedCovariantYonedaRestriction_of_iso e))

end

end HigherToposTheory.ToposShape
