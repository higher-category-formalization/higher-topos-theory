module

import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.InfinityToposTruncationConnectivity

/-!
# Effective epimorphisms of spaces and their `0`-truncations

HTT Proposition 7.2.1.14 in the ∞-topos of spaces.

1. The base point `pt ⟶ B(ℤ/2)` is not an equivalence, but its `0`-truncation is the identity of the
   point. So it is an effective epimorphism.
2. For every left adjoint `L` of the inclusion `τ≤0 spaces ⊆ spaces` and every map `f` of Kan
   complexes, `L f` is an effective epimorphism of the ordinary category `h(τ≤0 spaces)` if and only
   if `f` is surjective on path components (HTT Corollary 7.2.1.15).
3. The inclusion of a point into the set with two elements is not an effective epimorphism, also
   after `0`-truncation.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.InfinityToposTruncationConnectivity (isFinal_pt)
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.EffectiveEpimorphismZeroTruncation

/-- The point is `0`-truncated. -/
theorem isTruncatedObject_pt : IsTruncatedObject 0 (spaces.ofKan (KanCat.of pt)) :=
  ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)

/-- The point, as an object of `τ≤0 spaces`. -/
noncomputable def discretePoint : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
  ⟨spaces.ofKan (KanCat.of pt), (mem_fullSubcategory_obj_zero _ _).2 isTruncatedObject_pt⟩

/-- The base point of `B(ℤ/2)` is an effective epimorphism, since its `0`-truncation is the identity
of the point. It is not an equivalence. -/
example : IsEffectiveEpimorphism (spacesEdge basepoint) ∧
    ¬ IsIso (homMk (spacesEdge basepoint)) := by
  have := spacesAmbient.quasicategory
  refine ⟨?_, not_isIso_basepoint⟩
  have h₁ : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm (Edge.id (spaces.ofKan (KanCat.of pt))).edge) :=
    (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
      ⟨isTruncatedObject_pt, fun _ hz ↦ spacesAmbient.isIso_nativePrecomposition (n := 0) _
        (isNConnective_of_isIso _ (by rw [HomotopyCategory.homMk_id]; infer_instance) _) hz⟩
  have h₂ : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm (spacesEdge (toPt B2)).edge) :=
    (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
      ⟨isTruncatedObject_pt, fun _ hz ↦ spacesAmbient.isIso_nativePrecomposition (n := 0) _
        ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint) hz⟩
  refine (spacesTopos.isEffectiveEpimorphism_iff_effectiveEpi_homMk (t := discretePoint)
    (t' := discretePoint) (f₀ := Edge.id discretePoint) h₁ h₂ ?_).2 ?_
  · rw [Edge.map_id, HomotopyCategory.homMk_id]
    exact (Category.id_comp _).trans (comp_eq basepoint).symm
  · rw [HomotopyCategory.homMk_id]
    infer_instance

variable {L : spaces.{0} ⟶ (truncatedObjects 0 spaces.{0} : SSet.{1})}

/-- The inclusion of `τ≤0 spaces` has a left adjoint. -/
example [spaces.{0}.Quasicategory] : ∃ L : spaces.{0} ⟶ (truncatedObjects 0 spaces.{0} : SSet.{1}),
    IsQuasicategoryLeftAdjoint L (truncatedObjects 0 spaces.{0}).ι :=
  spacesTopos.isReflectiveSubcategory_truncated (by norm_num)

/-- **HTT Corollary 7.2.1.15**, in the ordinary category `h(τ≤0 spaces)`. -/
theorem effectiveEpi_iff_surjective_mapπ₀
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects 0 spaces.{0}).ι) {Y Z : SSet.{0}}
    [Y.KanComplex] [Z.KanComplex] (f : Y ⟶ Z) :
    EffectiveEpi (homMk ((spacesEdge f).map L)) ↔ Function.Surjective (SSet.mapπ₀ f) := by
  have := spacesAmbient.quasicategory
  exact (spacesTopos.isEffectiveEpimorphism_iff_effectiveEpi_homMk_map hL _).symm.trans
    (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ f)

/-- The `0`-truncation of the base point of `B(ℤ/2)` is an effective epimorphism, and that of a
point of the set with two elements is not. -/
example (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects 0 spaces.{0}).ι) :
    EffectiveEpi (homMk ((spacesEdge basepoint).map L)) ∧
      ¬ EffectiveEpi (homMk ((spacesEdge inlBool).map L)) :=
  ⟨(effectiveEpi_iff_surjective_mapπ₀ hL _).2 surjective_mapπ₀_basepoint,
    fun h ↦ not_surjective_mapπ₀_inlBool ((effectiveEpi_iff_surjective_mapπ₀ hL _).1 h)⟩

end HigherToposTheory.Examples.EffectiveEpimorphismZeroTruncation
