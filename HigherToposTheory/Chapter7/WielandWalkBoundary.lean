module

public import HigherToposTheory.Chapter7.WielandWalkBase

/-!
# Faces of a homogeneous walk

With mod-two coefficients, all faces have the same sign.
Separating the two endpoints leaves the interior sum indexed by adjacent steps.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.Walk

variable {n : ℕ}

/-- The normalized boundary deletes each vertex once. -/
theorem boundary (x : Fin (n+2) → V) :
    gen x ≫ (E.normalizedChainComplex R).d (n+1) n =
      ∑ i : Fin (n+2), gen (x ∘ i.succAbove) := by
  unfold gen
  rw [SSet.ιNormalizedChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  have face : E.δ i (Codiscrete.equivFun.symm x) =
      Codiscrete.equivFun.symm (x ∘ i.succAbove) := by
    apply Codiscrete.equivFun.injective
    rfl
  rw [face]
  rcases neg_one_pow_eq_or ℤ i.val with h | h <;> simp only [h, neg_smul, one_smul]
  exact ZModModule.neg_eq_self _

/-- Separate the first and last faces, including when the interior is empty. -/
theorem boundary_split (x : Fin (n+2) → V) :
    gen x ≫ (E.normalizedChainComplex R).d (n+1) n =
      gen (fun j => x j.succ) + gen (fun j => x j.castSucc) +
        ∑ i : Fin n, gen (x ∘ i.succ.castSucc.succAbove) := by
  rw [boundary, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero,
    funext Fin.zero_succAbove, Fin.succAbove_last, add_right_comm]
  rfl

end HigherToposTheory.WielandTower.Walk

namespace HigherToposTheory.WielandTower

export Walk (boundary boundary_split)

end HigherToposTheory.WielandTower
