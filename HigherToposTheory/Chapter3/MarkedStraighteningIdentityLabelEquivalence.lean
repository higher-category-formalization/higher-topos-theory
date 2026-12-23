module

public import HigherToposTheory.Chapter3.MarkedStraighteningCountableFullFaithfulness
public import HigherToposTheory.Chapter3.MarkedOriginalSkeletalEssentialImage
import all HigherToposTheory.Chapter3.MarkedStraighteningCountableFullFaithfulness
import all HigherToposTheory.Chapter3.MarkedOriginalSkeletalEssentialImage
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData

/-!
# Original marked straightening over the realized base

Combining essential surjectivity with full faithfulness gives the
original identity-label Quillen equivalence of HTT Theorem 3.2.0.1.
-/

open CategoryTheory HomotopicalAlgebra SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false

private theorem exists_markedOriginalIdentityLabelCriterion :
    ∃ M : MarkedOriginalObjectModelData.{u}, ∀ S : SSet.{u}, M.Criterion S := by
  obtain ⟨M, hStage, hEss⟩ := exists_markedOriginalSkeletalCriteria_and_RightEssentiallySurjective.{u}
  exact ⟨M, fun S ↦ markedOriginalCriterion_of_skeletalStages M S (fun n ↦ hStage n S) (hEss S)⟩

public section

/-- The original identity-label marked straightening adjunction is a
Quillen equivalence over every simplicial base, with the Cartesian
slice model and the enriched projective model. -/
theorem exists_originalMarkedStraighteningIdentityLabelEquivalence :
    ∃ (slice : ∀ S : SSet.{u}, ModelCategory (MarkedSSetOver S))
      (projective : ∀ B : SmallSimplicialCategory.{u}, ModelCategory (MarkedSimplicialPresheafDiagram B))
      (quillen : ∀ S, letI := slice S; letI := projective (coherentRealization.obj S)
        IsQuillenAdjunction (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S)))),
      (∀ S, @cofibrations (MarkedSSetOver S) _ (slice S).categoryWithCofibrations = cofibrationsOver S) ∧
      (∀ S, @weakEquivalences (MarkedSSetOver S) _ (slice S).categoryWithWeakEquivalences =
        cartesianEquivalences S) ∧
      (∀ S (X : MarkedSSetOver S), letI := slice S; IsCofibrant X) ∧
      (∀ B, letI := projective B; cofibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveCofibrations B) ∧
      (∀ B, letI := projective B; weakEquivalences (MarkedSimplicialPresheafDiagram B) =
        projectiveWeakEquivalences B) ∧
      (∀ B, letI := projective B; fibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveFibrations B) ∧
      (∀ B, letI := projective B; trivialFibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveTrivialFibrations B) ∧
      (∀ S : SSet.{u}, letI := slice S; letI := projective (coherentRealization.obj S)
        (quillen S).WeakEquivalenceCriterion) := by
  obtain ⟨M, h⟩ := exists_markedOriginalIdentityLabelCriterion.{u}
  exact ⟨M.slice, M.projective, M.quillen, M.slice_cofibrations, M.slice_weak,
    M.slice_all_cofibrant, M.projective_cofibrations, M.projective_weak, M.projective_fibrations,
    M.projective_trivialFibrations, h⟩

end
end HigherToposTheory
