module

public import HigherToposTheory.Chapter7.WielandWalkBase
import HigherToposTheory.Chapter7.WielandWalkFirst
import HigherToposTheory.Chapter7.WielandWalkLast
import HigherToposTheory.Chapter7.WielandWalkSplit

/-!
# The two end faces of an alternating shuffle
-/

public section

namespace HigherToposTheory.WielandTower.Walk

/-- The first step translates the starting vertex of the shortened walk. -/
theorem first_sum (n p : ℕ) (v : V) :
    ∑ A ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard p,
        gen (fun j : Fin (n+1) => path A v j.succ) =
      (if p = 0 then 0 else shuffle n (p-1) (v + (1,0))) + shuffle n p (v + (0,1)) := by
  rw [split_at p 0]
  simp only [first_insert, first_path, shuffle]

/-- Removing the last step preserves the starting vertex. -/
theorem last_sum (n p : ℕ) (v : V) :
    ∑ A ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard p,
        gen (fun j : Fin (n+1) => path A v j.castSucc) =
      (if p = 0 then 0 else shuffle n (p-1) v) + shuffle n p v := by
  rw [split_at p (Fin.last n)]
  simp only [last_insert, last_path, shuffle]

end HigherToposTheory.WielandTower.Walk
