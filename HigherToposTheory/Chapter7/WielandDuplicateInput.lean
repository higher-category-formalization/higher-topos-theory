module

public import HigherToposTheory.Chapter7.WielandDuplicateLevel
public import Mathlib.Data.Fintype.Powerset

/-!
# The initial square in the duplication formula

For the prime-two approach to HTT Warning 7.2.2.31, a square on the product
of the labelled variables doubles exactly the exponents in a chosen subset.
The total degree forces every tuple positive on that subset to be its indicator.
-/

namespace HigherToposTheory.WielandUnstableSquares

open scoped Classical

variable {n k : ℕ}

private lemma eq_of_mass_eq {x y : Fin n → ℕ} (hle : x ≤ y) (hm : mass x = mass y) :
    x = y :=
  hle.eq_of_not_lt fun hlt => (mass_strictMono hlt).ne hm

private lemma mass_indicator (s : Finset (Fin n)) :
    mass (fun i => if i ∈ s then 1 else 0) = n + s.card := by
  calc
    _ = ∑ i : Fin n, (1 + if i ∈ s then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp

private lemma reaches_zero_iff (y : Level n (n + k)) :
    Reaches 0 y.val ↔ ∃ s : {s : Finset (Fin n) // s.card = k},
      y.val = fun i => if i ∈ s.val then 1 else 0 := by
  constructor
  · intro h
    let s := Finset.univ.filter fun i => 0 < y.val i
    have he : y.val = fun i => if i ∈ s then 1 else 0 := by
      funext i
      rcases h i with hi | hi <;> simp [s, hi]
    refine ⟨⟨s, Nat.add_left_cancel (n := n) ?_⟩, he⟩
    rw [← mass_indicator, ← he, y.property]
  · rintro ⟨s, he⟩ i
    rw [he]
    by_cases hi : i ∈ s.val <;> simp [hi]

private lemma good_iff_indicator (y : Level n (n + k))
    (s : {s : Finset (Fin n) // s.card = k}) :
    DupGood s.val y.val ↔ y.val = fun i => if i ∈ s.val then 1 else 0 := by
  constructor
  · intro h
    symm
    apply eq_of_mass_eq
    · intro i
      by_cases hi : i ∈ s.val
      · simpa only [ite_eq_left hi] using (show 1 ≤ y.val i from h i hi)
      · simp [hi]
    · rw [mass_indicator, s.property, y.property]
  · intro he i hi
    simp [he, hi]

/-- At the initial monomial, the coefficient of a square counts the
size-`k` subsets along which the output tuple can be duplicated. -/
public theorem tuple_start_sq_apply (y : Level n (n + k)) :
    (tupleAction n).sq k n (fun _ => 1) y =
      ∑ s : {s : Finset (Fin n) // s.card = k},
        if DupGood s.val y.val then (1 : ZMod 2) else 0 := by
  let z : Level n n := ⟨0, by simp [mass]⟩
  rw [tuple_sq_apply, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · change (if Reaches 0 y.val then (1 : ZMod 2) else 0) = _
    split
    next hr =>
      obtain ⟨s, hs⟩ := (reaches_zero_iff y).mp hr
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _),
        ite_eq_left ((good_iff_indicator y s).mpr hs)]
      intro t _ hne
      apply ite_eq_right
      intro ht
      apply hne
      apply Subtype.ext
      ext i
      have he := congrFun (((good_iff_indicator y t).mp ht).symm.trans hs) i
      by_cases ht' : i ∈ t.val <;> by_cases hs' : i ∈ s.val <;> simp [ht', hs'] at he ⊢
    next hr =>
      symm
      exact Finset.sum_eq_zero fun s _ => ite_eq_right fun h =>
        hr ((reaches_zero_iff y).mpr ⟨s, (good_iff_indicator y s).mp h⟩)
  · intro x _ hx
    exact (hx (Subtype.ext (eq_of_mass_eq (x := z.val) (y := x.val)
      (fun _ => Nat.zero_le _) (z.property.trans x.property.symm)).symm)).elim

end HigherToposTheory.WielandUnstableSquares
