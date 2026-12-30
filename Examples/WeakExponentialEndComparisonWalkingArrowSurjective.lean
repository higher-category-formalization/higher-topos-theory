module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSurjective
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all Examples.WeakExponentialEndComparisonWalkingArrow

/-!
For `Z = (0 → 1)` and `E = (1 → 2)` in `N(Fin 3)`, the actual comparison
hits the component of the section glued from `0012` and `0122`. On the
nonidentity indexing edge, the comparison evaluates the same transformation
as on the two twisted legs, not a separately chosen diagonal. Both tetrahedra
are already normalized, so this section has a unique strict preimage.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev diagonalIndex : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])

private theorem movingComparison :
    ∃ t : (Δ[0] : SSet.{0}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) s) ∧
      MappingEnd.edgeAt (t ≫ rightTransformationsToEnd Z E) diagonalIndex =
        ((ihom.ev Δ[1]).app C).app (op ⦋1⦌)
          (diagonalIndex, (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge) := by
  obtain ⟨t, h⟩ := rightTransformationsToEnd_surjective_stdSimplex_one s
  exact ⟨t, h, rightTransformationsToEnd_edgeAt Z E t _⟩

private theorem gluedNormalized : walkingArrowEvaluation (walkingArrowSquare glued) = glued := by
  apply isPushout_walkingArrowTw.hom_ext
  · apply untwistSimplex.injective
    rw [evaluationLeft, glued, IsPushout.inl_desc]
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  · apply untwistSimplex.injective
    rw [evaluationRight, glued, IsPushout.inr_desc]
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl

private theorem movingUniquePreimage :
    ∃! t : (Δ[0] : SSet.{0}) ⟶ RightTransformations Z E, t ≫ rightTransformationsToEnd Z E = s := by
  obtain ⟨t, ht⟩ := (exists_rightTransformationsToEnd_eq_mappingEndPoint_iff
    glued glued_source glued_target).2 gluedNormalized
  exact ⟨t, ht, fun _ h ↦ rightTransformationsToEnd_injective_stdSimplex_one Z E (h.trans ht.symm)⟩

end
