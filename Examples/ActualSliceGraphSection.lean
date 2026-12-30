module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceGraphSection
import HigherToposTheory.Chapter6.FunctorFamilies
import all Examples.CofilteredSliceConeComparison

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceGraphSection

/-- At the actual point-to-two-point inclusion, projecting the graph triangle's
long side to the source coordinate gives that same inclusion. -/
theorem exists_actualSliceGraphSection_finiteInclusion :
    let C := spaces.{0}
    let E := (ihom (Δ[1] : SSet.{1})).obj C
    let f : (Δ[1] : SSet.{1}) ⟶ C :=
      SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let v := functionSpaceVertexEquiv (Δ[1] : SSet.{1}) C f
    ∃ t : (Δ[2] : SSet.{1}) ⟶ (ihom E).obj E,
      stdSimplex.δ 1 ≫ t ≫ (ihom E).map (arrowEndpoint C 0) ≫ evalAtVertex v C = f := by
  intro C E f v
  obtain ⟨j, l, t, _, _, _, _, _, _, hSource, _⟩ := exists_actualSliceGraphSections.{0}
  refine ⟨t, ?_⟩
  rw [← Category.assoc (stdSimplex.δ 1), ← Category.assoc, hSource, swapFamily_evaluation]
  change (functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C f) = f
  exact Equiv.symm_apply_apply _ _

/-- The same graph triangle whose long side recovers the point-to-two-point
inclusion has the three specified diagonal faces on identity arrows. -/
theorem exists_actualSliceGraphTriangle_identityFaces_finiteInclusion :
    let C := spaces.{0}
    let I := (Δ[1] : SSet.{1})
    let E := (ihom I).obj C
    let f : I ⟶ C := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let v := functionSpaceVertexEquiv I C f
    let a := arrowEndpoint C 0
    let p := targetEval C
    let d : C ⟶ E := curry (snd I C)
    ∃ (j : C ⟶ E) (l : I ⟶ (ihom (C ⊗ C)).obj E) (t : (Δ[2] : SSet.{1}) ⟶ (ihom E).obj E),
      stdSimplex.δ 1 ≫ t ≫ (ihom E).map a ≫ evalAtVertex v C = f ∧
      let t' := t ≫ (pre d).app E
      stdSimplex.δ 0 ≫ t' = l ≫ (pre (lift (𝟙 C) (𝟙 C))).app E ∧
      stdSimplex.δ 1 ≫ t' = actualSliceArrowCounit j ∧
      stdSimplex.δ 2 ≫ t' ≫ (ihom C).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint (𝟙 C) := by
  intro C I E f v a p d
  obtain ⟨j, l, t, _, _, _, _, ht₀, ht₁, hSource, ht₂, _⟩ := exists_actualSliceGraphSections.{0}
  refine ⟨j, l, t, ?_, actualSliceGraphTriangle_restrictIdentity j l t ht₀ ht₁ ht₂⟩
  rw [← Category.assoc (stdSimplex.δ 1), ← Category.assoc, hSource, swapFamily_evaluation]
  change (functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C f) = f
  exact Equiv.symm_apply_apply _ _

end Examples.ActualSliceGraphSection
