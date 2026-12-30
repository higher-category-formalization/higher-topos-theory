module

import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafClassPullbackStability
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLocal
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlus
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusSheaf

/-!
Import and exposure check for the plus-construction modules of HTT §6.2.2.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``sheafClass,
  ``IsLeftExactSheafification,
  ``isTopologicalReflectiveSubcategory_siteSheaves_of_isLeftExact,
  ``topologyEquivTopologicalClassesOfIsLeftExact,
  ``isSheaf_of_isSiteSheaf,
  ``isLocalEquivalence_plusUnitAt,
  ``IsTransfinitePlus,
  ``exists_isTransfinitePlus,
  ``IsTransfinitePlus.isLeftExact,
  ``IsTransfinitePlus.mem_arrowsInvertedBy,
  ``PlusIterationIsSheaf,
  ``isLeftExactSheafification_of_plusIterationIsSheaf,
  ``topologyEquivTopologicalClassesOfPlusIterationIsSheaf,
  ``precompositionTransformation,
  ``isEquivalenceEdge_of_two_triangles,
  ``isEquivalenceEdge_corepresentedEdge,
  ``PlusDiagonal,
  ``isSiteSheaf_of_plusDiagonal,
  ``exists_diagonal_triangles,
  ``PlusFiller,
  ``exists_plusDiagonal_of_plusFiller,
  ``plusDiagonal_of_plusFiller,
  ``PlusStable,
  ``plusIterationIsSheaf_of_plusStable,
  ``isLeftExactSheafification_of_plusStable,
  ``topologyEquivTopologicalClassesOfPlusStable,
  ``isLeftExactSheafification_iff_isPullbackStable_sheafClass,
  ``isTopologicalReflectiveSubcategory_siteSheaves_of_isPullbackStable,
  ``topologyEquivTopologicalClassesOfIsPullbackStable]

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

-- The sheaf class unfolds to the strongly saturated closure of the covering monomorphisms.
example : sheafClass J = stronglySaturatedClosure.{u + 1, u} (coveringMonos J) :=
  rfl

-- Step (b) of the printed proof of HTT Proposition 6.2.2.7 gives left exact sheafification.
example (κ : Cardinal.{u}) (h : PlusIterationIsSheaf J κ) : IsLeftExactSheafification J :=
  isLeftExactSheafification_of_plusIterationIsSheaf h

-- A presheaf whose plus unit is an equivalence is a sheaf, by HTT Remark 6.2.2.15.
example (hD : PlusDiagonal J) (G : (presheaves C) _⦋0⦌)
    (hu : IsEquivalenceEdge (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J G).edge)) :
    IsSiteSheaf J G :=
  isSiteSheaf_of_plusDiagonal hD G hu

-- Step (b) itself follows from stability of the transfinite plus construction and HTT Remark
-- 6.2.2.15 in mapping-space form.
example (κ : Cardinal.{u}) (hS : PlusStable J κ) (hD : PlusDiagonal J) :
    PlusIterationIsSheaf J κ :=
  plusIterationIsSheaf_of_plusStable hS hD

-- HTT Remark 6.2.2.15 holds once the filler `x : j(C) ⟶ U†` is supplied.
example (hF : PlusFiller J) : PlusDiagonal J :=
  plusDiagonal_of_plusFiller hF

-- Left exact sheafification is equivalent to pullback stability of the sheaf class.
example : IsLeftExactSheafification J ↔ IsPullbackStableArrowClass (sheafClass J) :=
  isLeftExactSheafification_iff_isPullbackStable_sheafClass J
