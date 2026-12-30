module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonNormalization
import all Examples.WeakExponentialEndComparisonDescent

/-!
The moving matrix section is not normalized. Its actual normalization over
the twisted projection gives a comparison witness and simultaneously gives
normalizations on both vertices. The zero-dimensional lifting test also
applies to the original vertices without changing them.
-/

open CategoryTheory MonoidalCategory SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

private theorem movingVertices (i : Fin 2) :
    ExtendsCutNormalizations (boundary 0).ι (tw (stdSimplex.δ i) ≫ matSection) := by
  rw [boundary_zero, extendsCutNormalizations_bot]
  refine ⟨CartesianMonoidalCategory.fst _ _ ≫ tw (stdSimplex.δ i) ≫ matSection, ?_, ?_, ?_⟩
  · rw [ι₁_fst_assoc]
  · rw [Category.assoc]
  · rw [ι₀_fst_assoc]
    exact cutNormalized_stdSimplex_zero _

private theorem movingHomotopy :
    ∃ H : twistedArrow (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ twistedArrow matrixSet,
      IsCutNormalization matSection H ∧ ι₀ ≫ H ≠ matSection ∧
      ∀ i : Fin 2, IsCutNormalization (tw (stdSimplex.δ i) ≫ matSection)
        (tw (stdSimplex.δ i) ▷ Δ[1] ≫ H) := by
  obtain ⟨H, h⟩ := exists_isCutNormalization_stdSimplex_one matSource matTarget
  refine ⟨H, h, fun e ↦ matNotCompatible (cutCompatible_iff_cutNormalized.mpr ?_),
    fun i ↦ h.restrict (stdSimplex.δ i)⟩
  rw [← e]
  exact h.2.2

private theorem movingWitness :
    ∃ t : (Δ[0] : SSet.{0}) ⟶ RightTransformations rowZ rowE,
      t ≫ rightTransformationsToEnd _ _ ≠ matPoint ∧
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd _ _) matPoint) := by
  obtain ⟨_, h, _⟩ := movingHomotopy
  obtain ⟨t, ht⟩ := exists_comparisonHomotopy_of_isCutNormalization matSource matTarget h
  exact ⟨t, matMissed t, ht⟩

end
