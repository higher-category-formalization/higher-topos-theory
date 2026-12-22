module

import all HigherToposTheory.Chapter5.IndDensityClassifierComparison

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.IndDensityClassifierComparison
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open scoped Simplicial

namespace HigherToposTheory.Examples.IndDensityClassifierComparison

noncomputable section

private abbrev C := (Δ[1] : SSet.{0})
private abbrev x : ((SSet.uliftFunctor.{1, 0}).obj C) _⦋0⦌ :=
  ULift.up (stdSimplex.obj₀Equiv.symm 0)
private abbrev F := (printedYonedaEmbedding C).app (op ⦋0⦌) x
private abbrev f := printedPresheafMap C F
private abbrev P := originalDiagram f
private abbrev G := modelPresheaf P

/-- The actual cylinder on the walking arrow has the printed endpoints
and its vertical edges are invertible. Reversing it gives a homotopy
between the original presheaf maps. -/
theorem walkingArrowModelComparison :
    ∃ H : ((SSet.uliftFunctor.{1, 0}).obj C) ⊗ Δ[1] ⟶ spaces.{0}.op,
      ι₁ ≫ H = (SSet.uliftFunctor.{1, 0}).map (opFunctorCompOpFunctorIso.app C).inv ≫
        opFunctor.map (printedPresheafMap C F) ∧
      ι₀ ≫ H = (SSet.uliftFunctor.{1, 0}).map (opFunctorCompOpFunctorIso.app C).inv ≫
        opFunctor.map (printedPresheafMap C G) ∧
      (∀ v : ((SSet.uliftFunctor.{1, 0}).obj C) _⦋0⦌,
        Nonempty (Edge.mk' (SSet.yonedaEquiv (intervalEdge v ≫ H))).InvStruct) ∧
      AreHomotopic (printedPresheafMap C G) (printedPresheafMap C F) ∧
      LeftFibrationCovariantZigzag
        (Over.mk (opFunctor.map (printedYonedaDensityProjection C G)))
        (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap C G))) :=
  ⟨originalDiagramComparisonCylinder f, originalDiagramComparisonCylinder_one f,
    originalDiagramComparisonCylinder_zero f, originalDiagramComparisonCylinder_vertical_invertible f,
    originalDiagramComparison_areHomotopic f, model_density_classifier_zigzag P⟩

end

end HigherToposTheory.Examples.IndDensityClassifierComparison
