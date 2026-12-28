module

public import HigherToposTheory.Chapter7.WielandGridPartitionData

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPartition

open GridPath

variable {p q : ℕ}

/-- On a nontrivial grid path, the marked vertex shares a coordinate with a neighbor. -/
public theorem exclusive (h : 0 < p + q) (t : Flag p q) (hl : LoneL t) (hr : LoneR t) :
    False := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (p + q + 1), j.val + 1 = t.2.val ∨ t.2.val + 1 = j.val := by
    by_cases hz : t.2.val = 0
    · exact ⟨⟨1, by omega⟩, Or.inr (by simp [hz])⟩
    · exact ⟨⟨t.2.val - 1, by omega⟩, Or.inl (Nat.sub_add_cancel (by omega))⟩
  have hne : j ≠ t.2 := by omega
  have hL := hl j hne
  have hR := hr j hne
  have tj := t.1.total j
  have ti := t.1.total t.2
  rcases le_total j t.2 with hij | hij
  · have := t.1.ml hij
    have := t.1.mr hij
    omega
  · have := t.1.ml hij
    have := t.1.mr hij
    omega

end HigherToposTheory.WielandTower.GridPartition
