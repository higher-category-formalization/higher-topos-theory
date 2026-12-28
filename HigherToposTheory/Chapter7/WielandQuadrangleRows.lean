module

public import HigherToposTheory.Chapter7.WielandPairBasics
public import HigherToposTheory.Chapter7.WielandPairDelete

/-!
# Four-cycle relation for pair profiles

For HTT Warning 7.2.2.31, the boundary equation on a four-cycle compares
pair evaluations before and after shifting one endpoint.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- Apply the row test to the cycle through four vertices in increasing order. -/
theorem RowTest.quad {n : ℕ} {F : (Fin (n+2) → ZMod 2) → ZMod 2}
    (h : RowTest F) (a b c d : ℕ) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < n+3) :
    F (pairProfile (b-1) (d-1)) + F (pairProfile a (c-1)) +
      F (pairProfile b (d-1)) + F (pairProfile a c) = 0 := by
  let G : Fin (n+3) → Fin (n+3) → ZMod 2 := fun i =>
    if i.val = a ∨ i.val = c then pairProfile b d
    else if i.val = b ∨ i.val = d then pairProfile a c else 0
  have symmG : ∀ i j, G i j = G j i := by
    intro i j
    simp only [G, ite_apply, Pi.zero_apply, pairProfile]
    split_ifs <;> first | rfl | omega
  have diagG : ∀ i, G i i = 0 := by
    intro i
    simp only [G, ite_apply, Pi.zero_apply, pairProfile]
    split_ifs <;> first | rfl | omega
  have evenG : ∀ i, ∑ j, G i j = 0 := by
    intro i
    unfold G
    split_ifs
    · exact pairProfile_sum (by omega) hd (by omega)
    · exact pairProfile_sum (by omega) (by omega) (by omega)
    · simp
  have eq := h.boundary G symmG diagG evenG
  let A : Fin (n+3) := ⟨a, by omega⟩
  let B : Fin (n+3) := ⟨b, by omega⟩
  let C : Fin (n+3) := ⟨c, by omega⟩
  let D : Fin (n+3) := ⟨d, hd⟩
  have off : ∀ i ∈ Finset.univ, i ∉ ({A, B, C, D} : Finset (Fin (n+3))) →
      F (deletedRow G i) = 0 := by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, A, B, C, D] at hi
    have hg : G i = 0 := by unfold G; split_ifs <;> first | rfl | omega
    unfold deletedRow
    rw [hg]
    exact h.zero
  rw [← Finset.sum_subset (Finset.subset_univ _) off,
    Finset.sum_insert (by simp [Fin.ext_iff, A, B, C, D]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff, B, C, D]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff, C, D]; omega),
    Finset.sum_singleton] at eq
  have ga : G A = pairProfile b d := ite_eq_left (Or.inl rfl)
  have gb : G B = pairProfile a c := by
    unfold G; rw [ite_eq_right (show ¬(b = a ∨ b = c) by omega), ite_eq_left (Or.inl rfl)]
  have gc : G C = pairProfile b d := ite_eq_left (Or.inr rfl)
  have gd : G D = pairProfile a c := by
    unfold G; rw [ite_eq_right (show ¬(d = a ∨ d = c) by omega), ite_eq_left (Or.inr rfl)]
  unfold deletedRow at eq
  rw [ga, gb, gc, gd,
    deleted_pair A (a := b) (b := d) hab.ne' (hab.trans (hbc.trans hcd)).ne',
    deleted_pair B (a := a) (b := c) hab.ne hbc.ne',
    deleted_pair C (a := b) (b := d) hbc.ne hcd.ne',
    deleted_pair D (a := a) (b := c) (hab.trans (hbc.trans hcd)).ne hcd.ne] at eq
  simpa only [A, B, C, D, ite_eq_right (not_lt.mpr hab.le), ite_eq_right (not_lt.mpr hbc.le),
    ite_eq_right (not_lt.mpr hcd.le), ite_eq_right (not_lt.mpr (hab.trans (hbc.trans hcd)).le),
    ite_eq_left hab, ite_eq_left hbc, ite_eq_left hcd, ite_eq_left (hab.trans (hbc.trans hcd)), add_assoc] using eq

end HigherToposTheory.WielandTower
