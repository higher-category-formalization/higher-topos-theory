module

import HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEdge
import all Examples.WeakExponentialEndComparisonIntervalBoundary
import all Examples.WeakExponentialEndComparisonRelativeEdge
import all Examples.WeakExponentialEndComparisonDescent

/-!
# A classifier edge which cannot recover the section strictly

The moving row diagram on the triangle is `0 → 1 → 2` in the matrix
quasicategory. The altered interior section has incompatible presentations
of one cut. Consequently even the edge classifying this section over the
lifted product cannot have the given point as its literal image.
-/

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev alteredPoint : (Δ[0] : SSet.{0}) ⟶ comparisonEnd row row :=
  mappingEndPoint interiorSection source_row target_row

private theorem row_moves (i j : Fin 3) (h : i ≠ j) :
    SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ row ≠
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{0}) ⟶ tri) ≫ row := by
  intro e
  exact h (congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ matrixSet ↦ SSet.yonedaEquiv f 0 0) e)

private theorem altered_missed (t : (Δ[0] : SSet.{0}) ⟶ RightTransformations row row) :
    t ≫ rightTransformationsToEnd row row ≠ alteredPoint := by
  intro h
  exact interior_missed ((existsUnique_comparisonPreimage_iff_cutCompatible source_row target_row).mp
    ⟨t, h, fun _ e ↦ rightTransformationsToEnd_injective_points row row (e.trans h.symm)⟩)

private theorem movingComparisonPoint :
    ∃ t : (Δ[0] : SSet.{0}) ⟶ RightTransformations row row,
      t ≫ rightTransformationsToEnd row row ≠ alteredPoint ∧
        Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd row row) alteredPoint) := by
  let : matrixSet.Quasicategory := matrixQuasi
  obtain ⟨t, h⟩ := rightTransformationsToEnd_surjective alteredPoint
  exact ⟨t, altered_missed t, h⟩

private theorem movingClassifierEdge :
    ∃ e : ((ihom tri).obj matrixSet).Edge (diagramVertex row) (diagramVertex row),
      ClassifiedEndSectionMatchesEdge alteredPoint e ∧
        diagramEdgeRightTransformation e ≫ rightTransformationsToEnd row row ≠ alteredPoint := by
  let : matrixSet.Quasicategory := matrixQuasi
  obtain ⟨e, h⟩ := exists_classifiedEndSectionMatchesEdge alteredPoint
  exact ⟨e, h, altered_missed _⟩

end
