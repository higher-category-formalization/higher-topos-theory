module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# Nondegenerate permutation tuples
-/

public section

open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange

/-- A homogeneous simplex is nondegenerate exactly when every step changes vertex. -/
theorem reduced_iff {n : ℕ} (x : Tuple n) :
    Reduced x ↔ Codiscrete.equivFun.symm x ∈ (E Exchange.S).nonDegenerate n := by
  cases n with
  | zero => simp [Reduced]
  | succ n =>
    rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ]
    constructor
    · intro hx h
      obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp h
      apply hx i
      have e : Codiscrete.equivFun y ∘ i.predAbove = x :=
        congrArg Codiscrete.equivFun hy
      rw [← e, Function.comp_apply, Function.comp_apply,
        Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    · intro hx i hi
      apply hx
      refine Set.mem_iUnion.mpr ⟨i, Codiscrete.equivFun.symm (x ∘ i.castSucc.succAbove), ?_⟩
      apply Codiscrete.equivFun.injective
      funext j
      change x (i.castSucc.succAbove (i.predAbove j)) = x j
      by_cases hj : j = i.castSucc
      · rw [hj, Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, hi]
      rw [Fin.succAbove_predAbove hj]

end HigherToposTheory.WielandTower.ShuffleBasis
