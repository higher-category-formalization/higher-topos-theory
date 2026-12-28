module

public import HigherToposTheory.Chapter7.WielandDuplicateSquare
public import HigherToposTheory.Chapter7.WielandSplitLift
public import HigherToposTheory.Chapter7.WielandSubsetSum
import HigherToposTheory.Chapter7.WielandDuplicateProfile
import HigherToposTheory.Chapter7.WielandHighPowers

/-!
# Duplicating labels in a split test

In the tensor calculation for HTT Warning 7.2.2.31, every high label can
be split. Only the selected low labels can obstruct duplication, and the
lifted test sees exactly the resulting low tuple.
-/

namespace HigherToposTheory.WielandUnstableSquares

open scoped Classical

variable {B l c : ℕ}

private theorem splitTest_relabel {m n d : ℕ} (h : d ≤ B) (T : OpSpan c l)
    (z : Level d (2 ^ (B + l + 1) + l)) (x : Level m (2 ^ (B + l + 1))) (y : Level n l)
    (σ : Fin (m + n) ≃ Fin d) (e : (joinLevel x y).val = z.val ∘ σ) :
    splitTest l c h T z = if heq : n = c then testOp n l (heq.symm ▸ T) y else 0 := by
  obtain rfl := Fin.equiv_iff_eq.mp ⟨σ⟩
  rw [splitTest_symmetric h T z (joinLevel x y) ⟨σ, e⟩, splitTest_joinLevel]
  by_cases heq : n = c
  · subst c
    simp
  · simp [heq]

/-- Duplication on a joined tuple leaves only the low selection in the split test. -/
public theorem dupPull_splitTest_joinLevel {a b i j k : ℕ}
    (u : Finset (Fin a)) (v : Finset (Fin b))
    (hu : u.card = i) (hv : v.card = j) (hs : (joinSubset u v).card = k)
    (h : a + b + k ≤ B) (T : OpSpan c l)
    (x : Level a (2 ^ (B + l + 1))) (y : Level b l) :
    dupPull (joinSubset u v) hs (splitTest l c h T) (joinLevel x y) =
      if heq : b + j = c then dupPull v hv (testOp (b + j) l (heq.symm ▸ T)) y else 0 := by
  have hx : DupGood u x.val := by
    intro r _
    exact Nat.lt_trans (Nat.zero_lt_succ l) (high_powers (by omega) x.val x.property r)
  have good : DupGood (joinSubset u v) (joinLevel x y).val ↔ DupGood v y.val := by
    constructor
    · intro hg r hr
      simpa [joinLevel] using hg (Fin.natAdd a r) (by simpa using hr)
    · intro hy r
      refine Fin.addCases ?_ ?_ r
      · intro t
        simpa [joinLevel] using hx t
      · intro t
        simpa [joinLevel] using hy t
  simp only [dupPull, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hy : DupGood v y.val
  · rw [dite_eq_left (good.mpr hy)]
    obtain ⟨σ, e⟩ := dupValues_join_perm u v hu hv hs x.val y.val
    rw [splitTest_relabel h T (dupLevel _ hs (joinLevel x y) (good.mpr hy))
      (dupLevel u hu x hx) (dupLevel v hv y hy) σ e]
    simp [hy]
  · simp [hy, good]

end HigherToposTheory.WielandUnstableSquares
