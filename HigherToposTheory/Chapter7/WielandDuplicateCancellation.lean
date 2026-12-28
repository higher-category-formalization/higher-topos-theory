module

public import HigherToposTheory.Chapter7.WielandDuplicateFixed
public import HigherToposTheory.Chapter7.WielandOperationTest

/-!
# Cancellation at a tuple with duplicated labels

In the prime-two argument for HTT Warning 7.2.2.31, a symmetric coefficient
function contributes in equal pairs away from the fixed tuples. Swapping the
first mismatched pair preserves the entire set of mismatches.
-/

namespace HigherToposTheory.WielandUnstableSquares

open Finset
open scoped Classical

variable {n k D E : ℕ} (s : Finset (Fin n)) (hs : s.card = k)

private def mismatches (x : Level (n + k) D) : Finset (Fin k) :=
  univ.filter fun j => x.val (Fin.castAdd k (s.orderEmbOfFin hs j)) ≠ x.val (Fin.natAdd n j)

private def swapPair (j : Fin k) (x : Level (n + k) D) : Level (n + k) D :=
  let σ := Equiv.swap (Fin.castAdd k (s.orderEmbOfFin hs j)) (Fin.natAdd n j)
  ⟨x.val ∘ σ, (Equiv.sum_comp σ (fun i => (2 : ℕ) ^ x.val i)).trans x.property⟩

private theorem mismatches_swapPair (j : Fin k) (x : Level (n + k) D) :
    mismatches s hs (swapPair s hs j x) = mismatches s hs x := by
  have disj (a : Fin n) (b : Fin k) : Fin.castAdd k a ≠ Fin.natAdd n b := by
    intro h
    have : a.val = n + b.val := congrArg Fin.val h
    omega
  ext i
  simp only [mismatches, mem_filter, mem_univ, true_and]
  simp only [swapPair, Function.comp_apply]
  by_cases h : i = j
  · subst i
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ne_comm]
  · rw [Equiv.swap_apply_of_ne_of_ne
          ((Fin.castAdd_injective n k).ne ((s.orderEmbOfFin hs).injective.ne h)) (disj _ _),
        Equiv.swap_apply_of_ne_of_ne (disj _ _).symm ((Fin.natAdd_injective k n).ne h)]

/-- At a fixed target only fixed sources contribute to a symmetric square sum. -/
public theorem sum_reaches_eq_sum_dupFixed {f : Level (n + k) D → ZMod 2}
    (hf : SymmetricTest f) (z : Level (n + k) E) (hz : DupFixed s hs z.val) :
    (∑ x : Level (n + k) D, if Reaches x.val z.val then f x else 0) =
      ∑ x : Level (n + k) D with DupFixed s hs x.val,
        if Reaches x.val z.val then f x else 0 := by
  rw [← sum_filter_add_sum_filter_not univ (fun x : Level (n + k) D => DupFixed s hs x.val),
    add_eq_left]
  let off := univ.filter fun x : Level (n + k) D => ¬ DupFixed s hs x.val
  have mem (x : Level (n + k) D) : x ∈ off ↔ (mismatches s hs x).Nonempty := by
    simp [off, DupFixed, mismatches, Finset.Nonempty]
  let first (x : Level (n + k) D) (h : x ∈ off) :=
    (mismatches s hs x).min' ((mem x).mp h)
  have stays (x : Level (n + k) D) (h : x ∈ off) : swapPair s hs (first x h) x ∈ off := by
    rw [mem, mismatches_swapPair, ← mem]
    exact h
  refine sum_involution (fun x h => swapPair s hs (first x h) x) ?_ ?_ stays ?_
  · intro x h
    let j := first x h
    let σ := Equiv.swap (Fin.castAdd k (s.orderEmbOfFin hs j)) (Fin.natAdd n j)
    have hr : Reaches (swapPair s hs j x).val z.val ↔ Reaches x.val z.val := by
      have he := σ.surjective.forall (p := fun i =>
        z.val i = x.val i ∨ z.val i = x.val i + 1)
      simpa only [Reaches, swapPair, Function.comp_apply, σ,
        Equiv.apply_swap_eq_self (hz j)] using he.symm
    rw [hr, hf x (swapPair s hs j x) ⟨σ, rfl⟩, CharTwo.add_self_eq_zero]
  · intro x h _ he
    have hj : first x h ∈ mismatches s hs x := min'_mem _ _
    apply (mem_filter.mp hj).2
    have heq := congrFun (congrArg Subtype.val he) (Fin.natAdd n (first x h))
    simpa only [swapPair, Function.comp_apply, Equiv.swap_apply_right] using heq
  · intro x h
    have same (h' : swapPair s hs (first x h) x ∈ off) :
        first (swapPair s hs (first x h) x) h' = first x h := by
      unfold first
      congr 1
      exact mismatches_swapPair _ _ _ _
    rw [same (stays x h)]
    exact Subtype.ext (funext fun i => congrArg x.val (Equiv.swap_apply_self _ _ i))

end HigherToposTheory.WielandUnstableSquares
