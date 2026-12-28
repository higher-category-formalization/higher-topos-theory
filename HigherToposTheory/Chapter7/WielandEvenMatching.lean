module

public import HigherToposTheory.Chapter7.WielandPairProfile

/-!
# Matching the support of an even row

For the matrix test in HTT Warning 7.2.2.31, pair the nonzero entries of a row
and leave all other positions fixed.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- An even set of positions is exactly the set moved by an involution. -/
theorem even_matching {N : ℕ} (s : Finset (Fin N)) (hs : Even s.card) :
    ∃ p : Fin N → Fin N, Function.Involutive p ∧ ∀ i, p i ≠ i ↔ i ∈ s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [Nat.even_iff] at hs
    by_cases h : s.card = 0
    · rw [Finset.card_eq_zero.mp h]
      exact ⟨id, fun _ => rfl, by simp⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have ht : Even ((s.erase a).erase b).card := by
      rw [Nat.even_iff, Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
      omega
    obtain ⟨p, hp, hm⟩ := ih _ ((Finset.erase_ssubset hb').trans (Finset.erase_ssubset ha)) ht
    have pa : p a = a := by by_contra hn; simpa using (hm a).mp hn
    have pb : p b = b := by by_contra hn; simpa using (hm b).mp hn
    refine ⟨fun i => if i = a then b else if i = b then a else p i, ?_, ?_⟩
    · intro i
      by_cases ia : i = a
      · simp [ia, hab.symm]
      by_cases ib : i = b
      · simp [ib, hab.symm]
      have hia : p i ≠ a := fun e => ia (hp.injective (e.trans pa.symm))
      have hib : p i ≠ b := fun e => ib (hp.injective (e.trans pb.symm))
      simp [ia, ib, hia, hib, hp i]
    · intro i
      by_cases ia : i = a
      · simp [ia, hab.symm, ha]
      by_cases ib : i = b
      · simp [ib, hab.symm, hab, hb]
      simp [ia, ib, hm]

end HigherToposTheory.WielandTower
