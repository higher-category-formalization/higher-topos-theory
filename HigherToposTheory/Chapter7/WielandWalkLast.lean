module

public import HigherToposTheory.Chapter7.WielandWalkStep

/-!
# Last faces of alternating shuffles

Deleting the last vertex retains exactly the steps before the final position.
-/

public section

namespace HigherToposTheory.WielandTower.Walk

variable {n : ℕ}

private theorem path_castSucc (A : Finset (Fin n)) (C : Finset (Fin (n+1))) (v : V)
    (h : ∀ i : Fin n, i.castSucc ∈ C ↔ i ∈ A) :
    (fun j : Fin (n+1) => path C v j.castSucc) = path A v := by
  funext j
  induction j using Fin.induction with
  | zero => simp [path_zero]
  | succ i ih =>
    rw [Fin.castSucc_succ, path_succ, path_succ, ih]
    simp only [step, h]

/-- The last face drops a final vertical step. -/
theorem last_path (A : Finset (Fin n)) (v : V) :
    (fun j : Fin (n+1) => path (A.map (Fin.last n).succAboveEmb) v j.castSucc) =
      path A v := by
  apply path_castSucc
  intro i
  simp

/-- The last face drops a final horizontal step. -/
theorem last_insert (A : Finset (Fin n)) (v : V) :
    (fun j : Fin (n+1) =>
      path (insert (Fin.last n) (A.map (Fin.last n).succAboveEmb)) v j.castSucc) =
      path A v := by
  apply path_castSucc
  intro i
  simp [Fin.castSucc_ne_last]

end HigherToposTheory.WielandTower.Walk
