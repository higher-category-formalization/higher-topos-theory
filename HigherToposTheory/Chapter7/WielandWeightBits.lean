module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Summing over initial bits

On each simplex the first vertex determines the only possible initial bit.
Summing over both choices therefore recovers the bar cochain, so bilinearity
reduces the mixed cup product to a single evaluation.
-/

open CategoryTheory CategoryTheory.Limits SSet Opposite
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight

open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

noncomputable section

private def bar (p s : ℕ) := ((barCocycle2 s).app (op ⦋p⦌) (altSimplex p)).1.1

private theorem bits (p s : ℕ) : ∑ x, alt p s x = bar p s := by
  funext f
  rw [Finset.sum_apply]
  let v := fun j : Fin (s + 1) => ((f.toOrderHom j).val : ZMod 2)
  let P := fun x : ZMod 2 => ∀ j : Fin (s + 1), v j = x + (j.val : ZMod 2)
  have step (j : Fin s) :
      edgeLabel (B2.map f.op (altSimplex p)) j = v j.succ - v j.castSucc := by
    rw [b2_map_edgeLabel, altSimplex_map_toAdd, Nat.cast_sub]
    · exact f.toOrderHom.monotone (Fin.castSucc_le_succ j)
  have iffP : bar p s f = 1 ↔ P (v 0) := by
    unfold bar
    rw [barCocycle2_app_val, barEval_eq_one_iff]
    constructor
    · intro e j
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        have h := step j
        rw [e, altSimplex_edgeLabel] at h
        rw [sub_eq_iff_eq_add.mp h.symm, ih, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
          Nat.cast_one]
        ac_rfl
    · intro h
      apply eq_altSimplex_of_edgeLabel_eq_one
      intro j
      rw [step, h j.succ, h j.castSucc, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      rw [← add_assoc, add_sub_cancel_left]
  rw [Finset.sum_eq_single (v 0)]
  · change (if P (v 0) then 1 else 0) = bar p s f
    split
    · exact (iffP.mpr ‹_›).symm
    · exact ((zmod2_eq_zero_or_one _).resolve_right (mt iffP.mp ‹_›)).symm
  · intro x _ hx
    exact ite_eq_right fun h => hx (by simpa using (h 0).symm)
  · simp

private theorem collapse (p i s t : ℕ) (h : s + t = p + i) :
    (∑ x : ZMod 2, ∑ y : ZMod 2,
      cupKFun (N := p) (k := i) h (alt p s x) (alt p t y) (𝟙 ⦋p⦌)) =
      cupKFun h (bar p s) (bar p t) (𝟙 ⦋p⦌) := by
  have univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [← bits, ← bits]
  simp only [univ, Finset.sum_insert (show (0 : ZMod 2) ∉ ({1} : Finset _) by decide),
    Finset.sum_singleton, cupKFun_add_left, cupKFun_add_right, Pi.add_apply]
  ac_rfl

end

end HigherToposTheory.WielandTower.ShuffleWeight
