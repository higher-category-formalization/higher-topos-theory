module

public import HigherToposTheory.Chapter7.WielandSplitLabels

/-!
# Exhaustion by joined tuples

For the tensor calculation in HTT Warning 7.2.2.31, symmetric tests in the
combined degree are determined by their values on two consecutive blocks.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

variable {B l d : ℕ}

/-- Every tuple in the bounded range is a relabelling of a join. The high
block is nonempty, even when the low block is empty. -/
theorem exists_joinLevel_perm (hd : d ≤ B) (y : Level d (2 ^ (B + l + 1) + l)) :
    ∃ a b : ℕ, a + b = d ∧ 0 < a ∧
      ∃ x : Level a (2 ^ (B + l + 1)), ∃ z : Level b l,
        ∃ e : Fin (a + b) ≃ Fin d, (joinLevel x z).val = y.val ∘ e := by
  let s := lowSet l y.val
  have hm : ∑ i ∈ sᶜ, 2 ^ y.val i = 2 ^ (B + l + 1) :=
    highSet_mass hd y.val y.property
  have hp : 0 < sᶜ.card := by
    by_contra! h
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h), Finset.sum_empty] at hm
    exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hm.symm
  let x : Level sᶜ.card (2 ^ (B + l + 1)) :=
    ⟨fun i => y.val (sᶜ.equivFin.symm i),
      (sᶜ.equivFin.symm.sum_comp (fun i : ↥(sᶜ) => 2 ^ y.val i.val)).trans
        ((sᶜ.sum_coe_sort (fun i => 2 ^ y.val i)).trans hm)⟩
  let high : Fin sᶜ.card ≃ {i // i ∉ s} :=
    sᶜ.equivFin.symm.trans ((Equiv.refl _).subtypeEquiv (fun _ => Finset.mem_compl))
  let e := finSumFinEquiv.symm.trans ((Equiv.sumCongr high s.equivFin.symm).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ s))))
  refine ⟨_, _, s.card_compl_add_card.trans (Fintype.card_fin d), hp, x, lowTuple hd y, e, ?_⟩
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp only [joinLevel, Fin.append_left, Function.comp_apply, e, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd]
    rfl
  | right j =>
    simp only [joinLevel, Fin.append_right, Function.comp_apply, e, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- To prove a symmetric predicate throughout the bounded range, it suffices
to treat joins. The predicate may depend on the arity and its bound, so the
join case uses the two blocks directly without transporting their labels. -/
theorem joinLevel_induction
    (P : ∀ d : ℕ, d ≤ B → Level d (2 ^ (B + l + 1) + l) → Prop)
    (symm : ∀ {n} (hn : n ≤ B) (v w : Level n (2 ^ (B + l + 1) + l)),
      (∃ σ : Equiv.Perm (Fin n), w.val = v.val ∘ σ) → P n hn w → P n hn v)
    (join : ∀ {a b : ℕ} (_ : 0 < a) (hab : a + b ≤ B)
      (x : Level a (2 ^ (B + l + 1))) (z : Level b l), P (a + b) hab (joinLevel x z))
    (hd : d ≤ B) (y : Level d (2 ^ (B + l + 1) + l)) : P d hd y := by
  obtain ⟨a, b, rfl, ha, x, z, e, he⟩ := exists_joinLevel_perm hd y
  exact symm hd y (joinLevel x z) ⟨e, he⟩ (join ha hd x z)

end HigherToposTheory.WielandUnstableSquares
