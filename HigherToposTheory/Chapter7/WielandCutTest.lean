module

public import HigherToposTheory.Chapter7.WielandJoinSquares
public import HigherToposTheory.Chapter7.WielandOperationNaturality
public import HigherToposTheory.Chapter7.WielandTensorProjection

/-!
# Testing a coefficient of a polynomial tensor operation

Identifying the first block of variables with the polynomial variable turns
the test of a tensor coefficient into a sum over all labels of that block.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- Compute the test of a tensor cut by summing over the first block of mass `D`. -/
public theorem testOp_tensorCut {a b D l : ℕ} (T : OpSpan (a + b) (D + l)) (y : Level b l) :
    testOp b l ⟨tensorCut (d := a + b) (e := D + l) ⟨b, by omega⟩ ⟨l, by omega⟩ T.val,
      tensorCut_mem ⟨b, by omega⟩ ⟨l, by omega⟩ T⟩ y =
    ∑ x : Level a D, testOp (a + b) (D + l) T (joinLevel x y) := by
  have h := opSpan_natural T (joinHom a b) (fun _ => 1)
  dsimp only [joinHom] at h
  erw [joinMap_one a b] at h
  refine (congrArg (fun z : TensorGrade (tupleAction b) (D + l) => z ⟨l, by omega⟩ y) h).trans ?_
  refine (joinMap_apply a b (D + l) (testOp _ _ T) ⟨l, by omega⟩ y).trans ?_
  exact Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl _) (by simp)) _ _ (fun _ => rfl)

end HigherToposTheory.WielandUnstableSquares
