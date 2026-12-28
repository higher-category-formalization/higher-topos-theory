module

import all HigherToposTheory.Chapter7.WielandScalarBase
import all HigherToposTheory.Chapter7.WielandScalarRepeat
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Coboundary of an alternating characteristic cochain

On an alternating string, deleting the last vertex preserves the starting bit
and deleting the first flips it. On strings with a repeated bit the faces cancel.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane

private theorem alt_diff (p s : ℕ) (x : ZMod 2) :
    cobdry (alt p s x) = alt p (s + 1) x + alt p (s + 1) (x + 1) := by
  funext f
  rw [cobdry_zmod2_apply, Pi.add_apply]
  let v (j : Fin (s + 2)) : ZMod 2 := (f.toOrderHom j).val
  let P (y : ZMod 2) := ∀ j : Fin (s + 2), v j = y + (j.val : ZMod 2)
  let Q (i : Fin (s + 2)) := ∀ k : Fin (s + 1), v (i.succAbove k) = x + (k.val : ZMod 2)
  change (∑ i, if Q i then (1 : ZMod 2) else 0) =
    (if P x then 1 else 0) + (if P (x + 1) then 1 else 0)
  by_cases h : ∃ j : Fin (s + 1), v j.castSucc = v j.succ
  · obtain ⟨j, hj⟩ := h
    have bad (y : ZMod 2) : ¬ P y := by
      intro hy
      rw [hy, hy, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        ← add_assoc] at hj
      exact one_ne_zero (add_left_cancel (hj.symm.trans (add_zero _).symm))
    rw [ite_eq_right (bad x), ite_eq_right (bad (x + 1)), add_zero]
    exact repeat_zero s v x j hj
  have step (j : Fin (s + 1)) : v j.succ = v j.castSucc + 1 :=
    (show ∀ a b : ZMod 2, a ≠ b → b = a + 1 by decide) _ _ (fun e => h ⟨j, e⟩)
  have hv : P (v 0) := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => rw [step, ih, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
        Nat.cast_one, add_assoc]
  have full (y : ZMod 2) : P y ↔ v 0 = y :=
    ⟨fun e => by simpa using e 0, fun e => e ▸ hv⟩
  have hcast (k : Fin (s + 1)) : v k.castSucc = v 0 + (k.val : ZMod 2) := hv _
  have last : Q (Fin.last (s + 1)) ↔ v 0 = x := by
    simp only [Q, Fin.succAbove_last, hcast, add_left_inj, forall_const]
  have first : Q 0 ↔ v 0 = x + 1 := by
    simp only [Q, Fin.succAbove_zero, step, hcast, add_right_comm (v 0) _ 1,
      add_left_inj, forall_const]
    exact (show ∀ a b : ZMod 2, a + 1 = b ↔ a = b + 1 by decide) _ _
  rw [← Finset.sum_subset (Finset.subset_univ {Fin.last (s + 1), 0}),
    Finset.sum_pair (by simp)]
  · simp only [first, last, full]
  -- An interior deletion keeps both endpoints, shifting only the final index.
  intro i _ hi
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  refine ite_eq_right fun e => ?_
  have a := e 0
  have b := e (Fin.last s)
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using Fin.pos_of_ne_zero hi.2), hv,
    Fin.val_castSucc, add_left_inj] at a
  have le : i ≤ (Fin.last s).castSucc :=
    Nat.le_of_lt_succ (show i < Fin.last (s + 1) from lt_of_le_of_ne (Fin.le_last i) hi.1)
  rw [Fin.succAbove_of_le_castSucc _ _ le, hv, Fin.val_succ,
    Nat.cast_add, Nat.cast_one, ← add_assoc, a] at b
  exact one_ne_zero (add_left_cancel (b.trans (add_zero _).symm))

end HigherToposTheory.WielandTower.ShuffleWeight
