module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonBoundaryTransport
import all Examples.WeakExponentialEndComparisonRelativeEdge
import all Examples.WeakExponentialEndComparisonDescent

/-!
Transport on the moving edge fixture. Supply only stationary normalization
on the lifting side. Neither prescribed vertex path is stationary, and the
result cannot start at the original section.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section
local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

private theorem stationaryMatrix (a : twistedArrow Δ[1] ⟶ twistedArrow matrixSet)
    (hz : a ≫ twistedArrowSource matrixSet = twistedArrowSource _ ≫ rowZ)
    (he : a ≫ twistedArrowTarget matrixSet = twistedArrowTarget _ ≫ opFunctor.map rowE)
    (hn : CutNormalized (tw (boundary 1).ι ≫ a)) : NormalizesRel (boundary 1).ι a := by
  let : matrixSet.Quasicategory := matrixQuasi
  exact (extendsCutNormalizations_iff_normalizesRel (boundary 1).ι
    (rightFibrations_twistedArrowProjection _) rowZ rowE).mp
      (fun _ z e ↦ extendsCutNormalizations_stdSimplex_one z e) a hz he hn

private theorem transportedMatrix :
    ∃ H : twistedArrow (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ twistedArrow matrixSet,
      IsCutNormalization matSection H ∧ ι₀ ≫ H ≠ matSection ∧
      tw (boundary 1).ι ▷ Δ[1] ≫ H = prescribed ∧
      ∀ i : Fin 2, stdSimplex.δ 1 ≫ path i ≠ stdSimplex.δ 0 ≫ path i := by
  let : matrixSet.Quasicategory := matrixQuasi
  obtain ⟨H, h, e⟩ := (extendsCutNormalizations_iff_normalizesRel (boundary 1).ι
    (rightFibrations_twistedArrowProjection _) rowZ rowE).mpr stationaryMatrix
      matSection matSource matTarget prescribed prescribedValid
  refine ⟨H, h, ?_, e, pathsMove⟩
  intro w
  have hn := h.2.2
  rw [w] at hn
  exact matNotCompatible (cutCompatible_iff_cutNormalized.mpr hn)

end
