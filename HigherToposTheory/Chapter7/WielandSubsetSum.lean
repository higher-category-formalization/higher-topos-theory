module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Subsets of two consecutive blocks

For the prime-two tensor calculation in the approach to HTT Warning 7.2.2.31,
split the coordinates selected for duplication between the high and low blocks.
-/

namespace HigherToposTheory.WielandUnstableSquares

variable {a b : ℕ}

/-- Concatenate selections in the high and low blocks, in the order of `Fin.append`. -/
public def joinSubset (u : Finset (Fin a)) (v : Finset (Fin b)) : Finset (Fin (a + b)) :=
  (u.disjSum v).map finSumFinEquiv.toEmbedding

@[simp] public theorem card_joinSubset (u : Finset (Fin a)) (v : Finset (Fin b)) :
    (joinSubset u v).card = u.card + v.card := by
  rw [joinSubset, Finset.card_map, Finset.card_disjSum]

@[simp] public theorem castAdd_mem_joinSubset (u : Finset (Fin a)) (v : Finset (Fin b))
    (i : Fin a) : Fin.castAdd b i ∈ joinSubset u v ↔ i ∈ u := by
  simp [joinSubset, Finset.mem_map_equiv]

@[simp] public theorem natAdd_mem_joinSubset (u : Finset (Fin a)) (v : Finset (Fin b))
    (i : Fin b) : Fin.natAdd a i ∈ joinSubset u v ↔ i ∈ v := by
  simp [joinSubset, Finset.mem_map_equiv]

private abbrev Selections (a b k : ℕ) :=
  Σ j : Fin (k + 1), {v : Finset (Fin b) // v.card = j.val} ×
    {u : Finset (Fin a) // u.card = k - j.val}

private def combine {k : ℕ} (p : Selections a b k) :
    {s : Finset (Fin (a + b)) // s.card = k} :=
  ⟨joinSubset p.2.2.val p.2.1.val, by
    rw [card_joinSubset, p.2.2.property, p.2.1.property,
      Nat.sub_add_cancel (Nat.le_of_lt_succ p.1.isLt)]⟩

private theorem combine_bijective (a b k : ℕ) :
    Function.Bijective (combine (a := a) (b := b) (k := k)) := by
  constructor
  · rintro ⟨j, v, u⟩ ⟨j', v', u'⟩ h
    have h' : joinSubset u.val v.val = joinSubset u'.val v'.val := congrArg Subtype.val h
    obtain ⟨hu, hv⟩ := Finset.disjSum_inj.mp (Finset.map_injective _ h')
    have hj : j = j' := Fin.ext (v.property.symm.trans
      ((congrArg Finset.card hv).trans v'.property))
    subst j'
    rw [Subtype.ext hv, Subtype.ext hu]
  · rintro ⟨s, hs⟩
    let t : Finset (Fin a ⊕ Fin b) := finSumFinEquiv.finsetCongr.symm s
    have ht : t.toLeft.card + t.toRight.card = k := by
      rw [Finset.card_toLeft_add_card_toRight]
      exact (Finset.card_map _).trans hs
    refine ⟨⟨⟨t.toRight.card, by omega⟩, ⟨t.toRight, rfl⟩, ⟨t.toLeft, ?_⟩⟩, ?_⟩
    · change t.toLeft.card = k - t.toRight.card
      omega
    · apply Subtype.ext
      change finSumFinEquiv.finsetCongr (t.toLeft.disjSum t.toRight) = s
      rw [Finset.toLeft_disjSum_toRight]
      exact Equiv.apply_symm_apply _ _

/-- Group the selected coordinates by the number from the low block. -/
public theorem sum_joinSubset (k : ℕ) (f : Finset (Fin (a + b)) → ZMod 2) :
    (∑ s : {s : Finset (Fin (a + b)) // s.card = k}, f s.val) =
      ∑ j : Fin (k + 1), ∑ v : {v : Finset (Fin b) // v.card = j.val},
        ∑ u : {u : Finset (Fin a) // u.card = k - j.val}, f (joinSubset u.val v.val) := by
  let e := Equiv.ofBijective _ (combine_bijective a b k)
  have h := Fintype.sum_equiv e (fun p => f (combine p).val) (fun s => f s.val) (fun _ => rfl)
  rw [Fintype.sum_sigma] at h
  simpa only [Fintype.sum_prod_type, combine] using h.symm

/-- If only the low selection matters at size `k`, count the possible high
selections by a binomial coefficient in the prime field. -/
public theorem sum_joinSubset_of_low (k : ℕ) (f : Finset (Fin (a + b)) → ZMod 2)
    (g : Finset (Fin b) → ZMod 2)
    (h : ∀ u v, u.card + v.card = k → f (joinSubset u v) = g v) :
    (∑ s : {s : Finset (Fin (a + b)) // s.card = k}, f s.val) =
      ∑ j : Fin (k + 1), ∑ v : {v : Finset (Fin b) // v.card = j.val},
        (Nat.choose a (k - j.val) : ZMod 2) * g v.val := by
  rw [sum_joinSubset (a := a) (b := b)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
  have hv (u : {u : Finset (Fin a) // u.card = k - j.val}) :
      f (joinSubset u.val v.val) = g v.val := by
    apply h
    rw [u.property, v.property, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
    Fintype.card_fin, nsmul_eq_mul]

end HigherToposTheory.WielandUnstableSquares
