module

import HigherToposTheory.Chapter5.RelativeCoskeletonFactorization
import HigherToposTheory.Chapter5.FibrewisePathObject
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.OrthogonalityPrecomposition
import HigherToposTheory.Chapter7.SpacesConnectiveTruncatedFactorization
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

/-!
A `module` import of `HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity` exposes the
factorization system of connective and truncated morphisms of an ∞-topos and its consequences,
together with the vocabulary of their statements.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.LocalEquivalences Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``exists_relativeCoskeletonFactorization, ``exists_fibrewisePathObject,
    ``KanFibrationReplacement.hasLiftingProperty_boundary,
    ``isOrthogonal_iff_forall_isIso_nativePrecomposition,
    ``isLocalizationMorphism_iff_forall_isIso_nativePrecomposition,
    ``isTruncatedMorphism_iff_of_edge, ``isTruncatedMorphism_iff_of_homMk_comp_eq,
    ``isTruncatedMorphism_of_forall_map,
    ``isFactorizationSystem_of_isOrthogonal_of_exists,
    ``yonedaEquiv_symm_edge_mem_connectiveEdges_iff,
    ``yonedaEquiv_symm_edge_mem_truncatedEdges_iff,
    ``IsFactorizationSystem.exists_homMk_comp_eq,
    ``ConnectivityAmbient.isOrthogonal_of_mem,
    ``ConnectivityAmbient.isIso_homMk_of_isNConnective_of_isTruncatedMorphism,
    ``ConnectivityAmbient.isFactorizationSystem_of_exists,
    ``ConnectivityAmbient.isNConnective_succ_iff_of_isPullbackSquare,
    ``ConnectivityAmbient.isNConnective_map_of_isLeftExact,
    ``ConnectivityAmbient.isNConnective_of_forall_map,
    ``exists_connective_truncated_factorization_spaces,
    ``IsInfinityTopos.exists_connective_truncated_factorization,
    ``IsInfinityTopos.isFactorizationSystem_connective_truncated,
    ``IsInfinityTopos.exists_isLocalizationMorphism_truncated,
    ``IsInfinityTopos.isReflectiveSubcategory_truncated,
    ``IsInfinityTopos.isNConnective_of_isLocalizationMorphism,
    ``IsInfinityTopos.isNConnective_iff_isFinal_of_isLocalizationMorphism,
    ``IsInfinityTopos.isNConnective_iff_forall_isIso_nativePrecomposition,
    ``IsInfinityTopos.exists_isNConnective_map_areHomotopic,
    ``IsInfinityTopos.isNConnective_of_isPushout]

-- A connected object which is a set is a final object.
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {x o : X _⦋0⦌}
    (ho : IsFinal X o) (f : Edge x o) (hf : IsNConnective (connectivityDegreeOfInt 1) f)
    (hx : IsTruncatedObject 0 x) : IsIso (HomotopyCategory.homMk f) :=
  hX.connectivityAmbient.isIso_homMk_of_isNConnective_of_isTruncatedMorphism (n := 0) hf
    ((isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal o).2 ho).mono (by norm_num)) f).1 hx)
