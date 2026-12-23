module

public import HigherToposTheory.Chapter3.MarkedStraighteningSimplexEquivalence
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false

/-- The Cartesian and absolute model witnesses assemble the original
straightening Quillen equivalence over the standard simplex, with the
projective diagram model constructed on the same category as straightening. -/
theorem exists_coherentMarkedStraighteningSimplexQuillenEquivalence
    [IsLocallyPresentable.{u} MarkedSSet.{u}]
    [ModelCategory MarkedSSet.{u}]
    (hc : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hw : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (J : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} J]
    (hj : J.rlp = fibrations MarkedSSet.{u})
    (n : ℕ)
    [ModelCategory (MarkedSSetOver (Δ[n] : SSet.{u}))]
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver (Δ[n] : SSet.{u})) = cofibrationsOver _)
    (hWS : weakEquivalences (MarkedSSetOver (Δ[n] : SSet.{u})) = cartesianEquivalences _) :
    ∃ M : ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))),
      letI := M
      HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) = projectiveCofibrations _ ∧
      weakEquivalences (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) = projectiveWeakEquivalences _ ∧
      fibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) = projectiveFibrations _ ∧
      ∃ h : IsQuillenAdjunction (coherentMarkedStraighteningAdjunction
        (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))), h.leftDerived.IsEquivalence := by
  let B := coherentRealization.obj (Δ[n] : SSet.{u})
  obtain ⟨M, hC, hW, hF⟩ := exists_projectiveMarkedDiagramModelCategory_of_absolute (B := B) hc hw J hj
  let := M
  refine ⟨M, hC, hW, hF, coherentMarkedStraightening_isQuillenAdjunction (𝟙 B) hCS hWS hC hF, ?_⟩
  apply coherentMarkedStraightening_simplex_leftDerived_isEquivalence hc hw n hCS hWS hC hF
  intro F G f
  rw [weakEquivalence_iff, hW]
  rfl

end HigherToposTheory
