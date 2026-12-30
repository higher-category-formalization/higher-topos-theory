module

import HigherToposTheory.Chapter5.AdjointMappingSpaceVertices
import HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces

/-!
Narrow import test for the mapping spaces between slices in the undercategory of `LTop`: the public
names, seen from a module that imports only the final files.
-/

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``CategoryOfSimplices.reversal,
  ``oppositeKanIso,
  ``exists_op_homotopyEquivalence,
  ``map_opPoint_oppositeKanIso,
  ``undercategoryFiberOpIso,
  ``undercategoryFiberOpIso_homEquiv,
  ``undercategoryFiberOpIso_restrict,
  ``exists_equivalence_over_of_replacements,
  ``categoricalEquivalences_pullbackMap_of_kanFibrations,
  ``homToNerve,
  ``categoricalEquivalences_homToNerve,
  ``exists_equivalence_postcompositionFiber,
  ``exists_equivalence_precompositionFiber,
  ``exists_equivalence_leftMappingSpace_undercategory,
  ``undercategoryVertex,
  ``simplicialUndercategoryProjection_undercategoryVertex,
  ``leftMappingSpaceEdge,
  ``nerveIsoEdge,
  ``exists_equivalence_leftMappingSpace_undercategoryVertex,
  ``AdjunctionUnitTransformation.exists_mappingSpace_equivalence_homMk,
  ``lTopHomPoint,
  ``PathOver,
  ``pathOver_iff_map_eq,
  ``exists_edge_sectionPair_iff,
  ``isIso_homMk_inverseImageEdgeAt,
  ``IsFibreComparison,
  ``IsFibreComparison.unique,
  ``strictCompositionTriangle,
  ``IsPrecompositionComparison.unique,
  ``IsArrowComparison.unique,
  ``IsUndercategoryComparison,
  ``IsUndercategoryComparison.unique,
  ``IsAdjunctionComparison,
  ``IsAdjunctionComparison.homotopy,
  ``IsSectionPairInclusion.unique,
  ``IsLTopUnderComparison.unique,
  ``IsSliceComparison,
  ``IsSliceComparison.unique,
  ``LTopUnderPoint,
  ``LTopUnderPoint.HasFunctor,
  ``LTopUnderPoint.hasFunctor_iff,
  ``LTopUnderPoint.exists_hasFunctor,
  ``LTopUnderPoint.comparison,
  ``LTopUnderPoint.isIso_homMk_comparison,
  ``LTopUnderPoint.areHomotopic,
  ``LTopUnderPoint.MatchesSections,
  ``LTopUnderPoint.MatchesSections.unique,
  ``LTopUnderPoint.MatchesSections.congr,
  ``component_eq_iff_exists_matchesSections,
  ``homMk_eq_of_matchesSections,
  ``exists_equivalence_leftMappingSpace_lTop,
  ``exists_equivalence_leftMappingSpace_lTop_slice_slice]

/-- An importing module sees that the functor under `X` is determined by its edge. -/
example {A Z : LTopStrict.{u}} {ψ ψ' : A.val.1 ⟶ Z.val.1} (hψ : IsInverseImageFunctor ψ)
    (hψ' : IsInverseImageFunctor ψ') (h : lTopEdge hψ = lTopEdge hψ') : ψ = ψ' := by
  rw [← lTopEdgeFunctor_lTopEdge hψ, h, lTopEdgeFunctor_lTopEdge]

/-- An importing module sees what it means to match sections. -/
example {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ} (σ : LTopUnderPoint hp hφ)
    {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ} (h : σ.HasFunctor hψ)
    {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌} (α : Edge o (p.app (op ⦋0⦌) U)) {t : Z.val.1 _⦋0⦌}
    (β : Edge t (φ.app (op ⦋0⦌) U)) (s : Edge t (ψ.app (op ⦋0⦌) o))
    (hs : HomotopyCategory.homMk β ≫
        HomotopyCategory.homMk (inverseImageEdgeAt (σ.comparison h) U) =
      HomotopyCategory.homMk s ≫ HomotopyCategory.homMk (α.map ψ)) : σ.MatchesSections h α β :=
  ⟨s, hs⟩
