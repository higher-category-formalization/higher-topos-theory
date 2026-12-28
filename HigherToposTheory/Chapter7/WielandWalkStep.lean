module

public import HigherToposTheory.Chapter7.WielandWalkBase

/-!
# Successive vertices of an alternating shuffle
-/

public section

namespace HigherToposTheory.WielandTower.Walk

variable {n : ℕ}

/-- The empty prefix leaves the starting vertex unchanged. -/
theorem path_zero (A : Finset (Fin n)) (v : V) : path A v 0 = v := by
  simp [path]

/-- Crossing edge `i` adds its prescribed horizontal or vertical step. -/
theorem path_succ (A : Finset (Fin n)) (v : V) (i : Fin n) :
    path A v i.succ = path A v i.castSucc + step A i := by
  have hprefix : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp [le_iff_eq_or_lt, Fin.val_inj]
  simp only [path, Fin.val_succ, Fin.val_castSucc]
  rw [hprefix, Finset.sum_insert (by simp), add_comm (step A i), add_assoc]

end HigherToposTheory.WielandTower.Walk
