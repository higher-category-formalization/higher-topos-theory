module

public import HigherToposTheory.Chapter7.WielandPairBasics
public import HigherToposTheory.Chapter7.WielandPairDelete

/-!
# The triangle relation for face profiles

For HTT Warning 7.2.2.31, applying the boundary equation to a triangle
relates the three pair profiles obtained by deleting its vertices.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- Each vertex sees the other two in the order left after deletion. -/
theorem RowTest.triangle {n : ℕ} {F : (Fin (n+2) → ZMod 2) → ZMod 2} (h : RowTest F)
    (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < n+3) :
    F (pairProfile (b-1) (c-1)) + F (pairProfile a (c-1)) + F (pairProfile a b) = 0 := by
  have hac := hab.trans hbc
  have hb := hbc.trans hc
  have ha := hab.trans hb
  let G : Fin (n+3) → Fin (n+3) → ZMod 2 := fun i =>
    if i.val = a then pairProfile b c else
    if i.val = b then pairProfile a c else
    if i.val = c then pairProfile a b else 0
  have symm : ∀ i j, G i j = G j i := by
    intro i j
    unfold G
    split_ifs <;> simp only [pairProfile, Pi.zero_apply] <;>
      split_ifs <;> first | rfl | omega
  have diag : ∀ i, G i i = 0 := by
    intro i
    unfold G
    split_ifs <;> simp only [pairProfile, Pi.zero_apply] <;>
      split_ifs <;> first | rfl | omega
  have even : ∀ i, ∑ j, G i j = 0 := by
    intro i
    unfold G
    split_ifs
    · exact pairProfile_sum hb hc hbc.ne
    · exact pairProfile_sum ha hc hac.ne
    · exact pairProfile_sum ha hb hab.ne
    · simp
  let x : Fin (n+3) := ⟨a, ha⟩
  let y : Fin (n+3) := ⟨b, hb⟩
  let z : Fin (n+3) := ⟨c, hc⟩
  have hs : ∑ i ∈ ({x, y, z} : Finset _), F (deletedRow G i) = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) (h.boundary G symm diag even)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, x, y, z, not_or] at hi
    rw [show deletedRow G i = 0 by
          unfold deletedRow
          simp [G, hi.1, hi.2.1, hi.2.2, Pi.zero_def], h.zero]
  have hx : deletedRow G x = pairProfile (b-1) (c-1) := by
    unfold deletedRow
    simpa [G, x, hab.not_gt, hac.not_gt] using
      deleted_pair (n := n) x hab.ne' hac.ne'
  have hy : deletedRow G y = pairProfile a (c-1) := by
    unfold deletedRow
    simpa [G, y, hab.ne', hab, hbc.not_gt] using
      deleted_pair (n := n) y hab.ne hbc.ne'
  have hz : deletedRow G z = pairProfile a b := by
    unfold deletedRow
    simpa [G, z, hac.ne', hbc.ne', hac, hbc] using
      deleted_pair (n := n) z hac.ne hbc.ne
  rw [Finset.sum_insert (by simp [x, y, z, Fin.ext_iff, hab.ne, hac.ne]),
    Finset.sum_insert (by simp [y, z, Fin.ext_iff, hbc.ne]), Finset.sum_singleton,
    hx, hy, hz, ← add_assoc] at hs
  exact hs

end HigherToposTheory.WielandTower
