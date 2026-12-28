module

public import HigherToposTheory.Chapter7.WielandMixedFlip

/-!
# The mixed face pairing is an involution

For HTT Warning 7.2.2.31, the two endpoint rotations undo each other.
At an interior face the second flip exchanges the same two letters.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

variable {m p : ℕ}

@[simp] theorem mixedFlip_first (s : Placement m p) :
    mixedFlip (s, 0) = (moveLetters (finRotate (m+1)).symm s, Fin.last (m+1)) := by
  rfl

@[simp] theorem mixedFlip_last (s : Placement m p) :
    mixedFlip (s, Fin.last (m+1)) = (moveLetters (finRotate (m+1)) s, 0) := by
  simp only [mixedFlip, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem mixedFlip_inner (s : Placement m p) (i : Fin m) :
    mixedFlip (s, i.castSucc.succ) =
      (moveLetters (Equiv.swap i.castSucc i.succ) s, i.castSucc.succ) := by
  simp only [mixedFlip, Fin.cases_succ, Fin.lastCases_castSucc]

theorem moveLetters_cancel (e : Equiv.Perm (Fin (m+1))) (s : Placement m p) :
    moveLetters e (moveLetters e.symm s) = s := by
  apply Subtype.ext
  ext j
  simp only [moveLetters, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The involution required by the boundary cancellation in `MixedPairing.boundary`. -/
theorem mixedFlip_involutive (m p : ℕ) :
    Function.Involutive (mixedFlip (m := m) (p := p)) := by
  rintro ⟨s, j⟩
  cases j using Fin.cases with
  | zero => rw [mixedFlip_first, mixedFlip_last, moveLetters_cancel]
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, mixedFlip_last, mixedFlip_first]
      exact Prod.ext (moveLetters_cancel (finRotate (m+1)).symm s) rfl
    | cast i =>
      rw [mixedFlip_inner, mixedFlip_inner]
      exact Prod.ext (moveLetters_cancel (Equiv.swap i.castSucc i.succ) s) rfl

end HigherToposTheory.WielandTower
