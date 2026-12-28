module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# The boundary of a permutation edge
-/

public section

open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleLift
open Exchange ShuffleBasis

/-- Over the field with two elements the boundary is the sum of the endpoints. -/
theorem edge (x : Tuple 1) :
    gen x ≫ C.d 1 0 = gen (fun _ : Fin 1 => x 1) + gen (fun _ : Fin 1 => x 0) := by
  unfold gen C
  rw [SSet.ιNormalizedChainComplex_d, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, neg_smul, one_smul,
    ZModModule.neg_eq_self]
  congr 1 <;> apply congrArg ((E Exchange.S).ιNormalizedChainComplex (R := R)) <;>
    apply Codiscrete.equivFun.injective <;> funext i <;> fin_cases i <;> rfl

end HigherToposTheory.WielandTower.ShuffleLift
