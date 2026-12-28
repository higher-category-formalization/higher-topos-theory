module

public import HigherToposTheory.Chapter7.WielandDuplicateLevel

/-!
# Fixed tuples under swaps of duplicated labels

In the prime-two argument for HTT Warning 7.2.2.31, pair each selected
label with its copy in the final block, in increasing order.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- The two heights in every duplicated pair agree. -/
def DupFixed {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) (x : Fin (n + k) → ℕ) : Prop :=
  ∀ j : Fin k, x (Fin.castAdd k (s.orderEmbOfFin hs j)) = x (Fin.natAdd n j)

variable {n k D : ℕ} (s : Finset (Fin n)) (hs : s.card = k)

/-- A tuple is fixed by every paired swap precisely when it comes from
splitting the selected exponents of a tuple of the same degree. -/
theorem dupFixed_iff (x : Level (n + k) D) :
    DupFixed s hs x.val ↔ ∃ y : Level n D, ∃ h : DupGood s y.val, dupLevel s hs y h = x := by
  constructor
  · intro hx
    let y := fun i : Fin n => if i ∈ s then x.val (Fin.castAdd k i) + 1 else x.val (Fin.castAdd k i)
    have hy : DupGood s y := by
      intro i hi
      simp [y, hi]
    have recover : dupValues s hs y = x.val := by
      refine funext (Fin.addCases (fun i => ?_) fun j => ?_)
      · by_cases hi : i ∈ s <;> simp [y, hi]
      · simp [y, s.orderEmbOfFin_mem hs j, hx j]
    have degree : mass y = D := by
      rw [← mass_dupValues s hs y hy, recover, x.property]
    exact ⟨⟨y, degree⟩, hy, Subtype.ext recover⟩
  · rintro ⟨y, hy, rfl⟩ j
    change dupValues s hs y.val _ = dupValues s hs y.val _
    simp [s.orderEmbOfFin_mem hs j]

/-- The first block determines the original tuple when the selected heights
are positive. -/
theorem dupLevel_injective {y z : Level n D} (hy : DupGood s y.val) (hz : DupGood s z.val)
    (h : dupLevel s hs y hy = dupLevel s hs z hz) : y = z := by
  apply Subtype.ext
  funext i
  have e := congrFun (congrArg Subtype.val h) (Fin.castAdd k i)
  change dupValues s hs y.val _ = dupValues s hs z.val _ at e
  rw [dupValues_castAdd, dupValues_castAdd] at e
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, ite_eq_left hi] at e
    exact (Nat.sub_add_cancel (hy i hi)).symm.trans
      ((congrArg (· + 1) e).trans (Nat.sub_add_cancel (hz i hi)))
  · simpa [hi] using e

end HigherToposTheory.WielandUnstableSquares
