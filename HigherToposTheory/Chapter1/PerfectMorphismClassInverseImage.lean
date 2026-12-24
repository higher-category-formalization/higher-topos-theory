module

public import HigherToposTheory.Chapter1.AccessibleSubcategoryInverseImage
public import HigherToposTheory.Chapter1.PerfectIsomorphisms
import HigherToposTheory.Chapter1.PresentableArrowCategories
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Inverse images of perfect morphism classes

[HTT Corollary A.2.6.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=843)
uses the inverse-image criterion for accessible full subcategories on the
original arrow functor. Ordinary filtered colimits agree with `ℵ₀`-filtered
colimits. The poset form of accessibility supplies generator presentations
over directed posets in the same size universe.
-/

public section

open CategoryTheory Limits Cardinal

universe w v₁ v₂ u₁ u₂

namespace HigherToposTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private theorem preservesFilteredColimits_mapArrow [HasColimitsOfSize.{w,w} C] (F : C ⥤ D)
    [PreservesFilteredColimitsOfSize.{w,w} F] :
    PreservesFilteredColimitsOfSize.{w,w} F.mapArrow where
  preserves_filtered_colimits _ _ _ := preservesColimitsOfShape_mapArrow F

attribute [local instance] Cardinal.fact_isRegular_aleph0

private theorem isKappaAccessibleSubcategory_aleph0_of_perfect {W : MorphismProperty D}
    (hW : IsPerfectMorphismClass.{w} W) :
    IsKappaAccessibleSubcategory (fun A : Arrow D ↦ W A.hom) (ℵ₀ : Cardinal.{w}) := by
  apply (isKappaAccessibleSubcategory_iff_posets _ _).2
  refine ⟨?_, ?_⟩
  · intro J _ hJ
    let : IsFiltered J := (isCardinalFiltered_aleph0_iff J).1 hJ
    exact ⟨fun _ ⟨p⟩ ↦ hW.filteredColimits p.isColimit p.prop_diag_obj⟩
  · obtain ⟨Q, hQ, hQW, hGen⟩ := hW.smallGenerator
    refine ⟨Q, hQ, hQW, fun A hA ↦ ?_⟩
    obtain ⟨J, hJ, hFiltered, p⟩ := hGen A hA
    let : PartialOrder J := hJ
    exact ⟨J, hJ, (isCardinalFiltered_aleph0_iff J).2 hFiltered, p⟩

/-- **HTT Corollary A.2.6.14.** The inverse image of a perfect class along
a filtered-colimit-preserving functor between locally presentable categories
is perfect. Colimit closure is checked on the supplied arrow cocone, and the
generators obtained by inverse-image accessibility present the original arrows. -/
theorem IsPerfectMorphismClass.inverseImage [IsLocallyPresentable.{w} C]
    [IsLocallyPresentable.{w} D] {W : MorphismProperty D} (hW : IsPerfectMorphismClass.{w} W)
    (F : C ⥤ D) [PreservesFilteredColimitsOfSize.{w,w} F] :
    IsPerfectMorphismClass.{w} (W.inverseImage F) := by
  let : W.HasTwoOutOfThreeProperty := hW.twoOutOfThree
  let : PreservesFilteredColimitsOfSize.{w,w} F.mapArrow := preservesFilteredColimits_mapArrow F
  refine ⟨?_, inferInstance, ?_, ?_⟩
  · intro X Y f hf
    let : IsIso f := hf
    exact hW.containsIsomorphisms (F.map f) inferInstance
  · intro J _ _ G c hc h
    exact hW.filteredColimits (isColimitOfPreserves F.mapArrow hc) h
  · let : IsLocallyPresentable.{w} (Arrow C) := isLocallyPresentable_arrow C
    let : IsLocallyPresentable.{w} (Arrow D) := isLocallyPresentable_arrow D
    let : F.mapArrow.IsFinitelyAccessible :=
      Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
    let P : ObjectProperty (Arrow D) := fun A ↦ W A.hom
    have hP : IsKappaAccessibleSubcategory P (ℵ₀ : Cardinal.{w}) :=
      isKappaAccessibleSubcategory_aleph0_of_perfect hW
    obtain ⟨Q, hQ, hQW, hGen⟩ :=
      ((isKappaAccessibleSubcategory_iff_posets _ _).1 (hP.inverseImage F.mapArrow)).2
    refine ⟨Q, hQ, hQW, fun A hA ↦ ?_⟩
    obtain ⟨J, hJ, hFiltered, p⟩ := hGen A hA
    let : PartialOrder J := hJ
    exact ⟨J, hJ, (isCardinalFiltered_aleph0_iff J).1 hFiltered, p⟩

end HigherToposTheory
