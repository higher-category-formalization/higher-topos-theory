module

import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Truncations of two spaces, and the degree in HTT Proposition 6.5.1.12

By HTT Proposition 6.5.1.12, an object of an ∞-topos is `n`-connective if and only if its
`(n - 1)`-truncation is a final object. We look at two objects of the ∞-topos of spaces.

1. The space `B(ℤ/2)` is `1`-connective. So its `0`-truncation is the point: the map
   `B(ℤ/2) ⟶ pt`, which is not an equivalence, is a localization onto the `0`-truncated objects, and
   every other `0`-truncation of `B(ℤ/2)` is a final object.
2. The set `S` with two elements is `0`-connective. It is its own `0`-truncation, and it is not a
   final object. So for `n = 0` the `(n - 1)`-truncation cannot be replaced by the `n`-truncation.
   Also the map `S ⟶ pt` is `0`-connective and `0`-truncated, and it is not an equivalence. So the
   classes of `n`-connective and `n`-truncated morphisms do not form a factorization system.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.InfinityToposTruncationConnectivity

/-- The one-point space is a final object of the ∞-category of spaces. -/
theorem isFinal_pt : IsFinal spaces.{0} (spaces.ofKan (KanCat.of pt)) :=
  isFinal_onePointSpace

/-- If a pointed space is equivalent to the point, then its base point is an equivalence. -/
theorem isIso_of_isIso_toPt {Y : SSet.{0}} [Y.KanComplex] (s : pt ⟶ Y)
    (h : IsIso (homMk (spacesEdge (toPt Y)))) : IsIso (homMk (spacesEdge s)) := by
  have := spacesAmbient.quasicategory
  have hs := (comp_eq s).trans (HomotopyCategory.homMk_id _)
  exact (IsIso.eq_inv_of_hom_inv_id (f := homMk (spacesEdge (toPt Y))) (g := homMk (spacesEdge s))
    (by rw [← cancel_mono (homMk (spacesEdge (toPt Y))), Category.assoc, hs, Category.comp_id,
      Category.id_comp])) ▸ inferInstance

/-- The map `B(ℤ/2) ⟶ pt` is a `0`-truncation and not an equivalence. -/
example : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm (spacesEdge (toPt B2)).edge) ∧
    ¬ IsIso (homMk (spacesEdge (toPt B2))) := by
  have := spacesAmbient.quasicategory
  refine ⟨(isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2 ⟨?_, fun _ hz ↦
    spacesAmbient.isIso_nativePrecomposition (n := 0) _
      ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint) hz⟩,
    fun h ↦ not_isIso_basepoint (isIso_of_isIso_toPt basepoint h)⟩
  exact ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)

/-- Every `0`-truncation of `B(ℤ/2)` is a final object. -/
example [spaces.{0}.Quasicategory] {t : spaces.{0} _⦋0⦌}
    {τ : Edge (spaces.ofKan (KanCat.of B2)) t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm τ.edge)) : IsFinal spaces.{0} t :=
  (spacesTopos.isNConnective_iff_isFinal_of_isLocalizationMorphism (n := 1) (by norm_num)
    isFinal_pt (spacesEdge (toPt B2)) hτ).1
      ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint)

/-- The map from the set with two elements to the point is `0`-connective. -/
theorem isNConnective_zero_toPt_discBool :
    IsNConnective (connectivityDegreeOfInt 0) (spacesEdge (toPt discBool)) := by
  have := spacesAmbient.quasicategory
  exact (isNConnective_zero_iff _).2 (spacesAmbient.isEffectiveEpimorphism_of_comp
    (comp_eq inlBool) ((isNConnective_zero_iff _).1 (isNConnective_of_isIso
      (Edge.id (spaces.ofKan (KanCat.of pt)))
        (by rw [HomotopyCategory.homMk_id]; infer_instance) 0)))

/-- The set with two elements is not equivalent to the point. -/
theorem not_isIso_toPt_discBool : ¬ IsIso (homMk (spacesEdge (toPt discBool))) := fun h ↦ by
  have := spacesAmbient.quasicategory
  exact not_isEffectiveEpimorphism_inlBool ((isNConnective_zero_iff _).1
    (isNConnective_of_isIso _ (isIso_of_isIso_toPt inlBool h) 0))

/-- The set `S` with two elements is `0`-connective, the identity of `S` is a `0`-truncation, and
`S` is not a final object. -/
example : IsNConnective (connectivityDegreeOfInt 0) (spacesEdge (toPt discBool)) ∧
    IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm (Edge.id (spaces.ofKan (KanCat.of discBool))).edge) ∧
      ¬ IsFinal spaces.{0} (spaces.ofKan (KanCat.of discBool)) := by
  have := spacesAmbient.quasicategory
  refine ⟨isNConnective_zero_toPt_discBool,
    (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
      ⟨isTruncatedObject_ofKan_discreteKan Bool, fun _ hz ↦
        spacesAmbient.isIso_nativePrecomposition (n := 0) _ (isNConnective_of_isIso _
          (by rw [HomotopyCategory.homMk_id]; infer_instance) _) hz⟩, fun h ↦ ?_⟩
  exact not_isIso_toPt_discBool ((isTruncatedMorphism_neg_two_iff_isIso _).1
    ((isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt) _).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 h)))

/-- For `n = 0` the `n`-connective and the `n`-truncated morphisms of spaces do not form a
factorization system: the map from the set with two elements to the point is in both classes. -/
example : ¬ IsFactorizationSystem (connectiveEdges spaces.{0} (connectivityDegreeOfInt 0))
    (truncatedEdges spaces.{0} 0) := fun F ↦ by
  have := spacesAmbient.quasicategory
  have hp : IsTruncatedMorphism 0 (spacesEdge (toPt discBool)) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)) _).1
        (isTruncatedObject_ofKan_discreteKan Bool)
  refine not_isIso_toPt_discBool ((isIso_homMk_mk'_iff (Equiv.apply_symm_apply _ _).symm).1
    (isEquivalenceEdge_of_isOrthogonal_self (F.orthogonal
      ((yonedaEquiv_symm_edge_mem_connectiveEdges_iff _).2 isNConnective_zero_toPt_discBool)
        ((yonedaEquiv_symm_edge_mem_truncatedEdges_iff _).2 hp))))

end HigherToposTheory.Examples.InfinityToposTruncationConnectivity
