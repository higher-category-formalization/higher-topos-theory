module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEdgeReduction
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonBoundaryTransport
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonEquivalence
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonIntervalBoundary

/-!
# Diagram edges for arbitrary classified end sections

The relative interval extension normalizes twisted sections of a simplex with
normalized boundary, keeping that boundary fixed. Transport in the fibration
of sections then allows a prescribed *moving* boundary. Applying this over the
skeleta of the index gives the surjectivity on components needed from
[GHN, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16).

The comparison is the canonical map out of the right mapping space, not an
abstract equivalence of spaces. In particular its image is only required to
contain a representative of each component, not every point of the end.
-/

public section

open CategoryTheory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

variable {K C : SSet.{u}} [C.Quasicategory] {Z E : K ⟶ C}

/-- Every point of the end is homotopic to the image of a right transformation.
Only the target needs to be a quasicategory. -/
theorem rightTransformationsToEnd_surjective
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) s) :=
  rightTransformationsToEnd_surjective_of_normalizesRel
    (fun _ _ _ a hz he hn ↦ IntervalShell.normalizesRel_boundary a hz he hn) s

/-- The chosen diagram edge classifies the given section up to homotopy over
the lifted product base, proved directly via stationary-boundary surjectivity. -/
theorem ClassifierEdge.exists_classifiedEndSectionMatchesEdge [K.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E),
      ClassifiedEndSectionMatchesEdge s e :=
  exists_classifiedEndSectionMatchesEdge_of_exists_homotopy s
    (rightTransformationsToEnd_surjective s)

end HigherToposTheory.WeakExponentialLimit
