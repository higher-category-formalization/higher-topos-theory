module

public import HigherToposTheory.Chapter7.WielandGridPathData

/-! # The grid path that traverses the right factor first -/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

/-- The path taking all right-coordinate steps before any left-coordinate step. -/
@[expose] def lastPath (p q : ℕ) : Grid p q where
  L i := ⟨i.val - q, by omega⟩
  R i := ⟨min i.val q, by omega⟩
  ml _ _ h := Fin.mk_le_mk.mpr (Nat.sub_le_sub_right h q)
  mr _ _ h := Fin.mk_le_mk.mpr (min_le_min h le_rfl)
  total i := Nat.sub_add_min_cancel i.val q

variable {p q : ℕ}

/-- Reaching the top of the right factor at position `q` determines the whole path. -/
theorem last_iff (a : Grid p q) :
    a = lastPath p q ↔ (a.R ⟨q, by omega⟩).val = q := by
  constructor
  · rintro rfl
    exact min_self q
  intro h
  let k : Fin (p + q + 1) := ⟨q, by omega⟩
  change (a.R k).val = q at h
  have hq : k.val = q := rfl
  have hk : (a.L k).val = 0 := by
    have := a.total k
    omega
  have hr (i) : (a.R i).val = min i.val q := by
    have ht := a.total i
    rcases le_total i k with hi | hi
    · have := a.ml hi
      omega
    · have := a.mr hi
      omega
  apply Grid.ext
  · intro i
    apply Fin.ext
    change (a.L i).val = i.val - q
    have ht := a.total i
    rw [hr] at ht
    omega
  · exact fun i => Fin.ext (hr i)

end HigherToposTheory.WielandTower.GridPath
