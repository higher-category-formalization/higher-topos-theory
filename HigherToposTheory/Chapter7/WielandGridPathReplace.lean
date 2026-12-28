module

public import HigherToposTheory.Chapter7.WielandGridPathData

/-! At a turn of a grid path, the other corner of the unit square gives
a distinct path with the same face opposite the marked vertex. -/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

variable {p q : ℕ}

private lemma monotone_update {n m : ℕ} {f : Fin n → Fin m} (hf : Monotone f)
    {i j k : Fin n} (hj : j.val + 1 = i.val) (hk : i.val + 1 = k.val)
    {x : Fin m} (hlo : f j ≤ x) (hhi : x ≤ f k) :
    Monotone (Function.update f i x) := by
  intro u v huv
  by_cases hu : u = i
  · subst u
    by_cases hv : v = i
    · exact le_of_eq (congrArg _ hv.symm)
    rw [Function.update_self, Function.update_of_ne hv]
    exact hhi.trans (hf (by omega))
  rw [Function.update_of_ne hu]
  by_cases hv : v = i
  · subst v
    rw [Function.update_self]
    exact (hf (by omega : u ≤ j)).trans hlo
  rw [Function.update_of_ne hv]
  exact hf huv

/-- At a turn one can interchange the horizontal and vertical steps. -/
theorem other (a : Grid p q) (i j k : Fin (p + q + 1))
    (hj : j.val + 1 = i.val) (hk : i.val + 1 = k.val)
    (hl : (a.L j).val + 1 = (a.L k).val) (hr : (a.R j).val + 1 = (a.R k).val) :
    ∃ b, Same a b i ∧ b ≠ a := by
  let x := if a.L i = a.L j then a.L k else a.L j
  let y := if a.R i = a.R j then a.R k else a.R j
  have hji : j ≤ i := by omega
  have hsum : x.val + y.val = i.val := by
    have := a.total j
    have := a.total i
    have := a.ml hji
    have := a.mr hji
    unfold x y
    split_ifs <;> omega
  let b : Grid p q := {
    L := Function.update a.L i x
    R := Function.update a.R i y
    ml := monotone_update a.ml hj hk (by unfold x; split <;> omega) (by unfold x; split <;> omega)
    mr := monotone_update a.mr hj hk (by unfold y; split <;> omega) (by unfold y; split <;> omega)
    total := by
      intro t
      by_cases ht : t = i
      · subst t
        simpa using hsum
      simpa [Function.update_of_ne ht] using a.total t }
  refine ⟨b, ?_, ?_⟩
  · intro t ht
    simp [b, Function.update_of_ne ht]
  · intro he
    have hx : x = a.L i := by simpa [b] using congrArg (fun c => c.L i) he
    unfold x at hx
    split at hx <;> omega

end HigherToposTheory.WielandTower.GridPath
