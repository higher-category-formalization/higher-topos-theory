module

import all Examples.SliceClassifyingTopos
import HigherToposTheory.Chapter6.ConnectedObjects
import HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SheafTopos
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import Mathlib.Topology.Order

/-!
# Mapping spaces between slices in `LTop` under `X`

- There is a map from `X_{/U}` to `X_{/V}` in the undercategory of `LTop` at `X` if and only if
  there is an arrow `V ⟶ U` in `X`.
- Let `X` be the ∞-topos of sheaves on the Sierpiński space, let `U` be the subterminal sheaf of the
  open point and let `1` be a final object. Then there is no map from `X_{/U}` to `X_{/1}` under
  `X`, but there is one in the other direction.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory.Examples.SliceClassifyingTopos
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.Examples.LTopUndercategoryMappingSpaces

/-- The mapping space from `X_{/U}` to `X_{/V}` in the undercategory of `LTop` at `X`. -/
noncomputable abbrev sliceMappingSpace {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X) : SSet.{u + 2} :=
  leftMappingSpace
    (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
      (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)))
    (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
      (Y := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ)))

/-- There is a map from `X_{/U}` to `X_{/V}` under `X` if and only if there is an arrow `V ⟶ U`. -/
theorem nonempty_sliceMappingSpace_iff {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage) :
    Nonempty ((sliceMappingSpace π ρ) _⦋0⦌) ↔ Nonempty (Edge V U) := by
  have := π.targetTopos.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hρ
  obtain ⟨Θ, hΘ, -⟩ := exists_equivalence_leftMappingSpace_lTop_slice_slice π η hη ρ θ hθ
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have := quasicategory_simplicialUndercategory
    (SSet.const (lTopVertex (.of π.targetTopos)) : (Δ[0] : SSet.{u + 2}) ⟶ LTop.{u})
  have : (sliceMappingSpace π ρ).KanComplex := leftMappingSpace_kanComplex _ _
  have := cylinderMappingFiber_kanComplex V U
  obtain ⟨g, -⟩ := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan Θ).1 hΘ
  exact ⟨fun ⟨x⟩ ↦ ⟨cylinderMappingFiberVertexEquiv V U (g.app (op ⦋0⦌) x).down⟩,
    fun ⟨a⟩ ↦ ⟨Θ.app (op ⦋0⦌) (ULift.up ((cylinderMappingFiberVertexEquiv V U).symm a))⟩⟩

/-- An arrow `V ⟶ U` gives a functor `X_{/U} ⟶ X_{/V}` whose composite with `X ⟶ X_{/U}` is
equivalent to `X ⟶ X_{/V}`. -/
theorem exists_functor_of_edge {X : SSet.{u + 1}} {U V : X _⦋0⦌} (a : Edge V U)
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage) :
    ∃ ψ : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
        simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X),
      IsInverseImageFunctor ψ ∧ AreHomotopic (π.inverseImage ≫ ψ) ρ.inverseImage := by
  have := π.targetTopos.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hρ
  obtain ⟨Θ, -, H⟩ := exists_equivalence_leftMappingSpace_lTop_slice_slice π η hη ρ θ hθ
  obtain ⟨ψ, hψ, h⟩ := exists_inverseImageFunctor_leftMappingSpaceEdge _ _
    (SSet.yonedaEquiv.symm (ULift.up ((cylinderMappingFiberVertexEquiv V U).symm a)) ≫ Θ)
  obtain ⟨β, hβ⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk (sliceUnitSection θ) ≫ HomotopyCategory.homMk (a.map ρ.inverseImage))
  exact ⟨ψ, hψ, (H a hψ h β hβ).areHomotopic⟩

/-- The ∞-topos of sheaves on the Sierpiński space. -/
noncomputable abbrev sierpinskiSheaves : SSet.{1} :=
  (LTopStrict.of (isInfinityTopos_sheavesOfSpace Sierpinski)).val.1

/-- For sheaves on the Sierpiński space there is a map under `X` from `X_{/1}` to the slice over the
open point, but there is none in the other direction. -/
theorem sliceMappingSpace_openPoint :
    ∃ (t : sierpinskiSheaves _⦋0⦌) (_ : IsFinal _ t)
      (π : GeometricMorphism.{0, 1} (simplicialOvercategory
        (SSet.const (openSubterminal openPoint) : (Δ[0] : SSet.{1}) ⟶ sierpinskiSheaves))
          sierpinskiSheaves)
      (ρ : GeometricMorphism.{0, 1} (simplicialOvercategory
        (SSet.const t : (Δ[0] : SSet.{1}) ⟶ sierpinskiSheaves)) sierpinskiSheaves),
      Nonempty ((sliceMappingSpace ρ π) _⦋0⦌) ∧ IsEmpty ((sliceMappingSpace π ρ) _⦋0⦌) := by
  have hX := isInfinityTopos_sheavesOfSpace Sierpinski
  have := hX.quasicategory_ambient
  obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace Sierpinski exists_isFinal_spaces.{0}
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice (openSubterminal openPoint)
  obtain ⟨ρ, hρ, -⟩ := hX.exists_geometricMorphism_slice t
  refine ⟨t, ht, π, ρ, (nonempty_sliceMappingSpace_iff ρ hρ π hπ).2 ?_, ⟨fun x ↦ ?_⟩⟩
  · obtain ⟨h⟩ : Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
      ((isTruncatedObject_neg_two_iff_isHFinal t).1
        ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (h.from (HomotopyCategory.mk _))
    exact ⟨e⟩
  · exact not_hasRetraction_openPoint ((hasRetraction_iff hX _).2
      ⟨t, ht, (nonempty_sliceMappingSpace_iff π hπ ρ hρ).1 ⟨x⟩⟩)

end HigherToposTheory.Examples.LTopUndercategoryMappingSpaces
