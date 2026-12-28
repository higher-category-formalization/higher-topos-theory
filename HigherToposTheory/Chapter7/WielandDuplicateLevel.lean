module

public import HigherToposTheory.Chapter7.WielandTupleSquares
public import Mathlib.Data.Finset.Sort

/-!
# Duplicating selected labels in a height tuple

In the prime-two tensor calculation for the Wieland example, split each
selected exponent into two equal powers of two. The first half stays in
place and the second halves are appended in increasing order of label.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

variable {n k D : ℕ}

/-- Lower the selected heights and append a copy of each lowered height. -/
def dupValues (s : Finset (Fin n)) (hs : s.card = k) (y : Fin n → ℕ) : Fin (n + k) → ℕ :=
  Fin.append (fun i => if i ∈ s then y i - 1 else y i)
    (fun j => y (s.orderEmbOfFin hs j) - 1)

/-- Each exponent to be split is divisible by two. -/
def DupGood (s : Finset (Fin n)) (y : Fin n → ℕ) : Prop :=
  ∀ i ∈ s, 0 < y i

@[simp] theorem dupValues_castAdd (s : Finset (Fin n)) (hs : s.card = k)
    (y : Fin n → ℕ) (i : Fin n) :
    dupValues s hs y (Fin.castAdd k i) = if i ∈ s then y i - 1 else y i :=
  Fin.append_left ..

@[simp] theorem dupValues_natAdd (s : Finset (Fin n)) (hs : s.card = k)
    (y : Fin n → ℕ) (j : Fin k) :
    dupValues s hs y (Fin.natAdd n j) = y (s.orderEmbOfFin hs j) - 1 :=
  Fin.append_right ..

theorem mass_dupValues (s : Finset (Fin n)) (hs : s.card = k) (y : Fin n → ℕ)
    (h : DupGood s y) : mass (dupValues s hs y) = mass y := by
  have copies : ∑ j, 2 ^ (y (s.orderEmbOfFin hs j) - 1) = ∑ i ∈ s, 2 ^ (y i - 1) := by
    exact (Finset.sum_map _ (s.orderEmbOfFin hs).toEmbedding (fun i => 2 ^ (y i - 1))).symm.trans
      (by rw [Finset.map_orderEmbOfFin_univ])
  have selected := Finset.sum_ite_mem Finset.univ s (fun i => 2 ^ (y i - 1) : Fin n → ℕ)
  rw [Finset.univ_inter] at selected
  unfold mass
  rw [Fin.sum_univ_add]
  simp only [dupValues_castAdd, dupValues_natAdd]
  rw [copies, ← selected, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, ite_eq_left hi, ← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel (h i hi)]
  · simp [hi]

/-- Duplicate selected labels without changing the total degree. -/
def dupLevel (s : Finset (Fin n)) (hs : s.card = k) (y : Level n D)
    (h : DupGood s y.val) : Level (n + k) D :=
  ⟨dupValues s hs y.val, (mass_dupValues s hs y.val h).trans y.property⟩

end HigherToposTheory.WielandUnstableSquares
