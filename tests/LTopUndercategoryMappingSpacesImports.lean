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
  ``exists_equivalence_leftMappingSpace_lTop,
  ``exists_inverseImageFunctor_leftMappingSpaceEdge,
  ``exists_equivalence_leftMappingSpace_lTop_slice_slice]

/-- An importing module sees that the functor under `X` is determined by its edge. -/
example {A Z : LTopStrict.{u}} {ψ ψ' : A.val.1 ⟶ Z.val.1} (hψ : IsInverseImageFunctor ψ)
    (hψ' : IsInverseImageFunctor ψ') (h : lTopEdge hψ = lTopEdge hψ') : ψ = ψ' := by
  rw [← lTopEdgeFunctor_lTopEdge hψ, h, lTopEdgeFunctor_lTopEdge]
