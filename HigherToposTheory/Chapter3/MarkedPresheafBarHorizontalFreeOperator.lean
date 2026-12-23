module

public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalSummands
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
public import HigherToposTheory.Chapter3.MarkedPresheafExtendFreeLift
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalSummands
import all HigherToposTheory.Chapter3.MarkedPresheafExtendFreeLift
import all HigherToposTheory.Chapter3.MarkedEvaluationFree

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)
  {n m : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (b : Fin (n + 1) → B)

private def horizontalSummandCoefficient :
    markedBarChain F n b ⟶
      (evaluate (b 0)).obj ((freeMarkedEvaluation ((b ∘ k.toOrderHom) 0)).obj
        (markedBarChain F m (b ∘ k.toOrderHom))) :=
  lift (toUnit _ ≫ sharpId (b 0)) (𝟙 _) ≫
    markedBarHorizontalCoefficientMap F (b 0) k b ≫
      (freeMarkedEvaluationFunctorValueIso (b 0) ((b ∘ k.toOrderHom) 0)
        (markedBarChain F m (b ∘ k.toOrderHom))).inv

/-- The original horizontal map on a free sector, with the new label word
selected by the actual simplex operator. -/
def horizontalFreeSummandMap :
    (freeMarkedEvaluation (b 0)).obj (markedBarChain F n b) ⟶
      (freeMarkedEvaluation ((b ∘ k.toOrderHom) 0)).obj (markedBarChain F m (b ∘ k.toOrderHom)) :=
  ((freeMarkedEvaluationAdjunction (b 0)).homEquiv _ _).symm (horizontalSummandCoefficient F k b)

private theorem horizontalFreeSummandMap_comp :
    horizontalBarFreeComparisonSummand F n b ≫ markedBarHorizontalDiagramMap F k.op =
      horizontalFreeSummandMap F k b ≫ horizontalBarFreeComparisonSummand F m (b ∘ k.toOrderHom) := by
  let A := freeMarkedEvaluationAdjunction (b 0)
  apply (A.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right A, Adjunction.homEquiv_naturality_right A]
  change A.homEquiv _ _ ((A.homEquiv _ _).symm (horizontalBarFreeCoefficient F n b)) ≫
      (evaluate (b 0)).map (markedBarHorizontalDiagramMap F k.op) =
    A.homEquiv _ _ ((A.homEquiv _ _).symm (horizontalSummandCoefficient F k b)) ≫
      (evaluate (b 0)).map (horizontalBarFreeComparisonSummand F m (b ∘ k.toOrderHom))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let j := horizontalBarFreeComparisonSummand F m (b ∘ k.toOrderHom)
  let e := freeMarkedEvaluationFunctorValueIso (b 0) ((b ∘ k.toOrderHom) 0)
    (markedBarChain F m (b ∘ k.toOrderHom))
  let μ := markedBarHorizontalEvaluationMapMarked F (b 0) k.op
  have h := horizontalBarFreeComparisonSummand_component F m (b ∘ k.toOrderHom) (b 0)
  change e.inv ≫ (evaluate (b 0)).map j = markedBarCoefficientInclusion F (b 0) m (b ∘ k.toOrderHom) at h
  have hk : (evaluate (b 0)).map (markedBarHorizontalDiagramMap F k.op) = μ :=
    markedBarHorizontalDiagramMap_component F k.op (b 0)
  change (lift (toUnit _ ≫ sharpId (b 0)) (𝟙 _) ≫ markedBarCoefficientInclusion F (b 0) n b) ≫
      (evaluate (b 0)).map (markedBarHorizontalDiagramMap F k.op) =
    (lift (toUnit _ ≫ sharpId (b 0)) (𝟙 _) ≫ markedBarHorizontalCoefficientMap F (b 0) k b ≫ e.inv) ≫
      (evaluate (b 0)).map j
  rw [hk, Category.assoc, Category.assoc, Category.assoc, h, markedBarHorizontalCoefficientMap_comp]

/-- The original free chart of a single label word. -/
def markedBarHorizontalFreeChart (n : ℕ) (b : Fin (n + 1) → B) :
    (freeMarkedEvaluation (b 0)).obj (markedBarChain F n b) ⟶
      (markedBarSimplicialDiagram F).obj (op ⦋n⦌) := by
  exact horizontalBarFreeComparisonSummand F n b

/-- On the actual free bar charts the original horizontal operator
factors through the original restricted summand. -/
theorem markedBarHorizontalFreeComparison_summand_operator :
    markedBarHorizontalFreeChart F n b ≫ (markedBarSimplicialDiagram F).map k.op =
      horizontalFreeSummandMap F k b ≫ markedBarHorizontalFreeChart F m (b ∘ k.toOrderHom) := by
  exact horizontalFreeSummandMap_comp F k b

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
