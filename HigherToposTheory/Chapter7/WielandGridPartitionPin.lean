module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-! # Recovering a uniquely occurring coordinate of a grid path -/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPartition

/-- A coordinate occurring only at the marked vertex is forced by the other
vertices of a path with unit step bounds and prescribed endpoints. -/
public theorem pin {n m : ℕ} (f g : Fin (n + 1) → Fin (m + 1))
    (hf : Monotone f) (hg : Monotone g)
    (step : ∀ i j, i ≤ j → (g j).val ≤ (g i).val + (j.val - i.val))
    (hz : g 0 = 0) (he : g (Fin.last n) = Fin.last m) (i : Fin (n + 1))
    (hs : ∀ j, j ≠ i → f j = g j) (hu : ∀ j, j ≠ i → f j ≠ f i) :
    f i = g i := by
  apply le_antisymm
  · by_cases hi : i = Fin.last n
    · rw [hi, he]
      exact Fin.le_last _
    have hlast : i.val ≠ n := fun h => hi (Fin.ext h)
    let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hij : i < j := Nat.lt_succ_self _
    have strict := lt_of_le_of_ne (hf hij.le) (hu j hij.ne').symm
    rw [hs j hij.ne'] at strict
    rcases (hg hij.le).eq_or_lt with e | h
    · exact strict.le.trans_eq e.symm
    have bound := step i j hij.le
    have : j.val = i.val + 1 := rfl
    omega
  · by_cases hi : i = 0
    · rw [hi, hz]
      exact Fin.zero_le _
    have hzero : i.val ≠ 0 := fun h => hi (Fin.ext h)
    let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have : j.val + 1 = i.val := Nat.sub_add_cancel (by omega)
    have hji : j < i := by omega
    have strict := lt_of_le_of_ne (hf hji.le) (hu j hji.ne)
    rw [hs j hji.ne] at strict
    have bound := step j i hji.le
    omega

end HigherToposTheory.WielandTower.GridPartition
