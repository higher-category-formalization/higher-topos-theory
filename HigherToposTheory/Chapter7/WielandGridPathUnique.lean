module

public import HigherToposTheory.Chapter7.WielandGridPathData

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

variable {p q : ℕ}

private lemma eq_of_left {a b : Grid p q} {i : Fin (p + q + 1)}
    (h : Same a b i) (hi : a.L i = b.L i) : a = b := by
  have left : ∀ j, a.L j = b.L j := fun j =>
    if e : j = i then e.symm ▸ hi else (h j e).1
  refine Grid.ext left fun j => Fin.ext ?_
  apply Nat.add_left_cancel (n := (a.L j).val)
  rw [a.total, left j, b.total]

/-- A marked face of a grid path has at most one other completion. -/
public theorem unique {a b c : Grid p q} {i : Fin (p + q + 1)}
    (hab : Same a b i) (hac : Same a c i) (hb : b ≠ a) (hc : c ≠ a) : b = c := by
  have hbc : Same b c i := fun j h =>
    ⟨(hab j h).1.symm.trans (hac j h).1, (hab j h).2.symm.trans (hac j h).2⟩
  apply eq_of_left hbc
  have nb : a.L i ≠ b.L i := fun e => hb (eq_of_left hab e).symm
  have nc : a.L i ≠ c.L i := fun e => hc (eq_of_left hac e).symm
  by_cases hi : i.val = 0
  · have := a.total i
    have := b.total i
    omega
  -- From the common predecessor the left coordinate stays put or increases by one.
  let j : Fin (p + q + 1) := ⟨i.val - 1, by omega⟩
  have pred : j.val + 1 = i.val := Nat.sub_add_cancel (by omega)
  have hj : j < i := by omega
  have step (x : Grid p q) :
      (x.L j).val ≤ (x.L i).val ∧ (x.L i).val ≤ (x.L j).val + 1 := by
    have := x.total j
    have := x.total i
    have := x.mr hj.le
    exact ⟨x.ml hj.le, by omega⟩
  have sa := step a
  have sb := step b
  have sc := step c
  rw [← (hab j hj.ne).1] at sb
  rw [← (hac j hj.ne).1] at sc
  omega

end HigherToposTheory.WielandTower.GridPath
