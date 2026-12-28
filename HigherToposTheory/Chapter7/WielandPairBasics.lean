module

public import HigherToposTheory.Chapter7.WielandPairProfile

/-!
# Pair profiles in the Wieland face test

For HTT Warning 7.2.2.31, pairs give rows of sum zero in the boundary
equation. The adjacency condition handles both empty and consecutive rows.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- Two distinct entries equal to one cancel modulo two. -/
theorem pairProfile_sum {N a b : ℕ} (ha : a < N) (hb : b < N) (hne : a ≠ b) :
    ∑ i : Fin N, pairProfile a b i = 0 := by
  have splitPair (i : Fin N) : pairProfile a b i =
      (if i = ⟨a, ha⟩ then 1 else 0) + (if i = ⟨b, hb⟩ then 1 else 0) := by
    by_cases hi : i.val = a
    · simp [pairProfile, Fin.ext_iff, hi, hne]
    · simp [pairProfile, Fin.ext_iff, hi]
  simp only [splitPair, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  decide

variable {n : ℕ} {F : (Fin (n+2) → ZMod 2) → ZMod 2}

/-- The zero row is an adjacent row with coefficient zero. -/
theorem RowTest.zero (h : RowTest F) : F 0 = 0 := by
  simpa only [ite_self, Pi.zero_def] using h.adj 0 0

/-- A pair at consecutive positions vanishes under the row test. -/
theorem RowTest.adjacent (h : RowTest F) (a : ℕ) (ha : a + 1 < n + 2) :
    F (pairProfile a (a + 1)) = 0 := by
  unfold pairProfile
  simpa only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] using
    h.adj ⟨a, Nat.lt_of_succ_lt_succ ha⟩ 1

end HigherToposTheory.WielandTower
