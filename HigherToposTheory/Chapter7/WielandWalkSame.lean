module

public import HigherToposTheory.Chapter7.WielandWalkRepeat
public import HigherToposTheory.Chapter7.WielandWalkStep

/-!
# Equal consecutive steps in an alternating shuffle
-/

public section

namespace HigherToposTheory.WielandTower
namespace Walk

/-- Two steps in the same direction return to the starting vertex, so deleting
the vertex between them gives a degenerate face. -/
theorem same_zero {n : ℕ} (A : Finset (Fin (n+1))) (v : V) (i : Fin n)
    (h : i.castSucc ∈ A ↔ i.succ ∈ A) :
    gen (path A v ∘ i.succ.castSucc.succAbove) = 0 := by
  apply skip_repeat
  have hs : step A i.castSucc = step A i.succ := by simp only [step, h]
  rw [path_succ, Fin.castSucc_succ, path_succ, hs, add_assoc, ZModModule.add_self, add_zero]

end Walk

export Walk (same_zero)

end HigherToposTheory.WielandTower
