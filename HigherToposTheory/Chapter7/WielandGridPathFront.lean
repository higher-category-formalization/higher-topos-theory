module

public import HigherToposTheory.Chapter7.WielandGridPathData

/-! # The grid path taking all left steps first -/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

/-- The path through the corner `(p, 0)`. -/
@[expose] def first (p q : ℕ) : Grid p q where
  L i := ⟨min i.val p, by omega⟩
  R i := ⟨i.val - p, by omega⟩
  ml _ _ h := Fin.mk_le_mk.mpr (min_le_min_right _ (Fin.le_def.mp h))
  mr _ _ h := Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (Fin.le_def.mp h) _)
  total i := by dsimp; omega

variable {p q : ℕ}

/-- Reaching the last left vertex by step `p` determines the entire path. -/
lemma first_iff (a : Grid p q) : a = first p q ↔ (a.L ⟨p, by omega⟩).val = p := by
  constructor
  · rintro rfl
    exact min_self p
  intro h
  let k : Fin (p + q + 1) := ⟨p, by omega⟩
  change (a.L k).val = p at h
  have hk : k.val = p := rfl
  have hL (i : Fin (p + q + 1)) : (a.L i).val = min i.val p := by
    rcases le_total i k with hi | hi
    · have hR := a.mr hi
      have htotal := a.total k
      have hiTotal := a.total i
      omega
    · have hle := a.ml hi
      omega
  apply Grid.ext
  · exact fun i => Fin.ext (hL i)
  · intro i
    apply Fin.ext
    change (a.R i).val = i.val - p
    have hiTotal := a.total i
    have hiL := hL i
    omega

end HigherToposTheory.WielandTower.GridPath
