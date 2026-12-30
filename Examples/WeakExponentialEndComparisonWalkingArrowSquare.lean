module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all Examples.WeakExponentialEndComparisonWalkingArrow

/-!
For the section with tetrahedra `0012` and `0122`, read back the square with
bottom `0 → 1` and top `1 → 2`. Its normalization lives over the original pair
of diagrams and its corresponding point of the end is homotopic to `s`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private theorem movingSquare : ι₀ ≫ walkingArrowSquare glued = Z ∧ ι₁ ≫ walkingArrowSquare glued = E :=
  ⟨walkingArrowSquare_source glued glued_source, walkingArrowSquare_target glued glued_target⟩

private theorem movingRetraction :
    walkingArrowSquare (walkingArrowEvaluation (walkingArrowSquare glued)) =
      walkingArrowSquare glued := walkingArrowSquare_evaluation _

private theorem movingNormalization :
    ∃ H : twistedArrow (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ twistedArrow C,
      ι₀ ≫ H = walkingArrowEvaluation (walkingArrowSquare glued) ∧ ι₁ ≫ H = glued ∧
      H ≫ twistedArrowProjection C = fst _ _ ≫
        prod.lift (twistedArrowSource _ ≫ Z) (twistedArrowTarget _ ≫ opFunctor.map E) :=
  walkingArrowNormalization glued glued_source glued_target

private theorem movingReadback :
    ∃ q : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ C, ι₀ ≫ q = Z ∧ ι₁ ≫ q = E ∧
      ∃ (hz : walkingArrowEvaluation q ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
        (he : walkingArrowEvaluation q ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E),
        Nonempty (SSet.Homotopy (mappingEndPoint _ hz he) s) := exists_walkingArrowSquare s

private theorem movingTransformation :
    ∃ (t : (Δ[0] : SSet.{0}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
        (diagramVertex Z) (diagramVertex E)) (y : (Δ[0] : SSet.{0}) ⟶ comparisonEnd Z E),
      (∀ d z, (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0] y).val.app d z =
        ((ihom.ev Δ[1]).app C).app (twistedArrowOrdinal.op.obj d)
          (z.1, (SSet.const (Y := twistedArrow ((ihom Δ[1]).obj C))
            (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge).app d z.2)) ∧
      Nonempty (SSet.Homotopy y s) := exists_walkingArrowTransformation s

end
