module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonTriangle
import all Examples.WeakExponentialEndComparisonEdgeCoskeleton
import all Examples.WeakExponentialEndComparisonRelativeEdge
import all Examples.WeakExponentialEndComparisonDescent

/-! The second chamber `001|112` sees the altered mixed entry at `(0,3)`.
Its neighbor `(0,4)` comes from `00|12` instead of `01|12`. Thus the
four tests actually detect the obstruction before transport. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private theorem secondChamberFails :
    matrixSet.map (triangleRepeatMap 1).op (triSection.app _ (triangleCell 1)) ≠
      triSection.app _ (triangleCell 1) := by
  let z := triSection.app (op ⦋2⦌) (triangleCell 1)
  let side (i : Fin 3) := arr.map (SimplexCategory.δ i).op (triangleCell 1)
  have entry (i : Fin 3) : alter (side i) = matrices.map (SimplexCategory.δ i).op z := by
    rw [← altered.choose_spec]
    exact triSection.naturality_apply _ _
  have h : z 0 3 = 2 := by
    change matrices.map (SimplexCategory.δ (1 : Fin 3)).op z 0 2 = _
    rw [← entry, alter, ite_eq_left ⟨rfl,rfl,rfl,rfl,rfl⟩]
  have h' : z 0 4 = 0 := by
    change matrices.map (SimplexCategory.δ (2 : Fin 3)).op z 0 2 = _
    rw [← entry, alter, ite_eq_right (fun e ↦ (by decide : (0 : Fin 3) ≠ 1) e.2.2.2.1)]
    rfl
  intro e
  have w : z 0 3 = z 0 4 := congrArg (fun a : matrixSet _⦋5⦌ ↦ a 0 4) e
  exact (by decide : (2 : Fin 3) ≠ 0) (h.symm.trans (w.trans h'))

private theorem movingFourTests : ¬ TriangleRepeats triSection ∧ RepeatsRel triSection := by
  refine ⟨fun h ↦ secondChamberFails (h 1), (repeatsRel_iff_normalizesRel _).mpr ?_⟩
  obtain ⟨H, h, _, w⟩ := movingTriangle
  exact ⟨H, h, w⟩

private theorem movingThreeSides :
    ∃ H : arr ⊗ Δ[1] ⟶ matrices, IsCutNormalization triSection H ∧
      TriangleRepeats (ι₀ ≫ H) ∧ bd ▷ Δ[1] ≫ H = prescribedTriangle ∧
      ∀ i : Fin 3, Functor.whiskerLeft twistedArrowOrdinal.op (boundary.ι i) ≫ ι₀ ≫
        prescribedTriangle ≠ Functor.whiskerLeft twistedArrowOrdinal.op (boundary.ι i) ≫ ι₁ ≫
          prescribedTriangle := by
  let : matrixSet.Quasicategory := matrixQuasi
  have lift := extendsCutNormalizations_triangle_of_repeatsRel row row (fun a z e n ↦
    (repeatsRel_iff_normalizesRel _).mpr (normalizesRel_of_presentedByEdges
      matrixEdges twistedMatrixEdges _ (bijective_boundary_edges 0) a z e n))
  obtain ⟨H, h, w⟩ := lift triSection triSection_source triSection_target _ prescribedTriangleValid
  exact ⟨H, h, (triangleRepeats_iff_cutNormalized _).mpr h.2.2, w, everySideMoves⟩

end
