module

public import Mathlib.Order.Fin.InsertNth

/-!
# Inserting a coordinate at a grid path cut
-/

public section

namespace HigherToposTheory.WielandTower.GridFaces

/-- A coordinate stays monotone when the inserted value separates the two sides of the cut. -/
theorem insert_mono {n m : ℕ} (i : Fin (n + 1)) (x : Fin m) (f : Fin n → Fin m)
    (hf : Monotone f)
    (h : ∀ j : Fin n, (j.val < i.val → f j ≤ x) ∧ (i.val ≤ j.val → x ≤ f j)) :
    Monotone (i.insertNth x f) := by
  cases n with
  | zero =>
    intro a b _
    have hab : a = b := by omega
    exact le_of_eq (congrArg _ hab)
  | succ n =>
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · exact Fin.insertNth_zero_monotone hf x ((h 0).2 le_rfl)
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · exact Fin.insertNth_monotone hf i x ((h i.castSucc).1 (Nat.lt_succ_self _))
        ((h i.succ).2 le_rfl)
    · exact Fin.insertNth_last_monotone hf x ((h (Fin.last n)).1 (Nat.lt_succ_self n))

end HigherToposTheory.WielandTower.GridFaces
