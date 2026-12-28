module

public import HigherToposTheory.Chapter7.WielandWalkStep

/-!
# First faces of alternating shuffles
-/

public section

namespace HigherToposTheory.WielandTower.Walk

variable {n : ℕ}

private theorem tail_path (A : Finset (Fin n)) (S : Finset (Fin (n+1))) (v : V)
    (h : ∀ i : Fin n, i.succ ∈ S ↔ i ∈ A) :
    (fun j : Fin (n+1) => path S v j.succ) = path A (v + step S 0) := by
  funext j
  induction j using Fin.induction with
  | zero => rw [path_succ, Fin.castSucc_zero, path_zero, path_zero]
  | succ i ih =>
    rw [path_succ S, ← Fin.succ_castSucc, ih, path_succ A]
    simp only [step, h]

/-- Deleting the initial vertex of a walk starting with a vertical step. -/
theorem first_path (A : Finset (Fin n)) (v : V) :
    (fun j : Fin (n+1) => path (A.map (0 : Fin (n+1)).succAboveEmb) v j.succ) =
      path A (v + (0,1)) := by
  rw [tail_path A]
  · simp [step, Finset.mem_map]
  · simp [Finset.mem_map]

/-- Deleting the initial vertex of a walk starting with a horizontal step. -/
theorem first_insert (A : Finset (Fin n)) (v : V) :
    (fun j : Fin (n+1) => path (insert 0 (A.map (0 : Fin (n+1)).succAboveEmb)) v j.succ) =
      path A (v + (1,0)) := by
  rw [tail_path A]
  · simp [step]
  · simp [Finset.mem_map]

end HigherToposTheory.WielandTower.Walk
