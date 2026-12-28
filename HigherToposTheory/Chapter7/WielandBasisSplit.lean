module

public import HigherToposTheory.Chapter7.WielandBasisChosen

/-!
# Splitting the based representatives of permutation chains

The distinguished words index the first summand. The remaining representatives
index the generators left unchanged when passing to the shuffle sums.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange CategoryTheory CategoryTheory.Limits SSet

noncomputable section

/-- Partition the based representatives into distinguished words and their complement. -/
def split (n : ℕ) : (Fin (n+1) ⊕ Other n) ≃ Based n := by
  classical
  refine (Equiv.sumCongr (Equiv.ofInjective chosen (chosen_injective n)) ?_).trans
    (Equiv.Set.sumCompl (Set.range chosen))
  apply Equiv.subtypeEquivRight
  intro x
  simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Ne, Subtype.ext_iff, chosen, eq_comm]

variable {n : ℕ}

@[simp] theorem split_inl (p : Fin (n+1)) : split n (.inl p) = chosen p := rfl

@[simp] theorem split_inr (z : Other n) : split n (.inr z) = z.val := rfl

end

end HigherToposTheory.WielandTower.ShuffleBasis
