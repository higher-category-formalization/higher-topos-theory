module

public import HigherToposTheory.Chapter7.WielandSplitMass
public import HigherToposTheory.Chapter7.WielandTupleJoin
import HigherToposTheory.Chapter7.WielandHighPowers

/-!
# Low labels in the ordered tuple test

For the prime-two approach to HTT Warning 7.2.2.31, the test on the factor of
degree `l` needs the low coordinates with their multiplicities. The enumeration
is immaterial because the test is invariant under coordinate permutations.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Read off the low labels, retaining a separate coordinate for every occurrence. -/
noncomputable def lowTuple {B l d : ℕ} (hd : d ≤ B) (v : Level d (2 ^ (B + l + 1) + l)) :
    Level (lowSet l v.val).card l := by
  let s := lowSet l v.val
  refine ⟨fun i => v.val (s.equivFin.symm i), ?_⟩
  exact (s.equivFin.symm.sum_comp (fun i : s => 2 ^ v.val i.val)).trans
    ((s.sum_coe_sort (fun i => 2 ^ v.val i)).trans (lowSet_mass hd v.val v.property))

/-- Reordering the input only reorders the extracted labels. -/
theorem lowTuple_perm {B l d : ℕ} (hd : d ≤ B) (v w : Level d (2 ^ (B + l + 1) + l))
    (h : ∃ σ : Equiv.Perm (Fin d), w.val = v.val ∘ σ) :
    ∃ e : Fin (lowSet l w.val).card ≃ Fin (lowSet l v.val).card,
      (lowTuple hd w).val = (lowTuple hd v).val ∘ e := by
  obtain ⟨σ, hσ⟩ := h
  let r : ↥(lowSet l w.val) ≃ ↥(lowSet l v.val) :=
    σ.subtypeEquiv (fun i => by simp [lowSet, hσ])
  refine ⟨(lowSet l w.val).equivFin.symm.trans (r.trans (lowSet l v.val).equivFin), ?_⟩
  funext i
  simp only [lowTuple, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrFun hσ _

/-- On a joined tuple the low labels are exactly those of the second block. -/
theorem lowTuple_joinLevel {B l a b : ℕ} (hd : a + b ≤ B)
    (u : Level a (2 ^ (B + l + 1))) (v : Level b l) :
    ∃ e : Fin b ≃ Fin (lowSet l (joinLevel u v).val).card,
      v.val = (lowTuple hd (joinLevel u v)).val ∘ e := by
  let s := lowSet l (joinLevel u v).val
  let f : Fin b → ↥s := fun i => ⟨Fin.natAdd a i, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [joinLevel] using low_powers v.val v.property i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => Fin.natAdd_injective b a (congrArg Subtype.val h), ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left j =>
      have hj := (Finset.mem_filter.mp hi).2
      simp only [joinLevel, Fin.append_left] at hj
      exact False.elim ((high_powers (Nat.le_trans (Nat.le_add_right a b) hd)
        u.val u.property j).not_ge (Nat.le_succ_of_le hj))
    | right j => exact ⟨j, rfl⟩
  refine ⟨(Equiv.ofBijective f hf).trans s.equivFin, ?_⟩
  funext i
  simp only [lowTuple, Function.comp_apply, Equiv.trans_apply, s, Equiv.symm_apply_apply]
  exact (Fin.append_right u.val v.val i).symm

end HigherToposTheory.WielandUnstableSquares
