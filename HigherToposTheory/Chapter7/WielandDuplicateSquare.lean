module

public import HigherToposTheory.Chapter7.WielandDuplicateLevel
public import HigherToposTheory.Chapter7.WielandOperationTest
import HigherToposTheory.Chapter7.WielandDuplicateCancellation
import HigherToposTheory.Chapter7.WielandDuplicateReach

/-!
# Pulling tuple coefficients back along duplication

In the prime-two tensor calculation for the Wieland example, a selected
exponent must split into two equal powers of two. Extend the pullback by
zero at tuples where such a split is impossible.
-/

namespace HigherToposTheory.WielandUnstableSquares

open scoped Classical

variable {n k D : ℕ}

/-- Evaluate a coefficient after splitting the exponents indexed by `s`. -/
@[expose] public noncomputable def dupPull (s : Finset (Fin n)) (hs : s.card = k) :
    (Level (n + k) D → ZMod 2) →ₗ[ZMod 2] (Level n D → ZMod 2) where
  toFun f y := if h : DupGood s y.val then f (dupLevel s hs y h) else 0
  map_add' f g := by
    funext y
    by_cases h : DupGood s y.val <;> simp [h]
  map_smul' c f := by
    funext y
    by_cases h : DupGood s y.val <;> simp [h]

/-- Duplication commutes with squares on symmetric coefficient functions.
At a duplicated output, symmetry cancels the inputs with unequal paired
heights. The remaining inputs correspond to the tuples that can be split. -/
public theorem dupPull_sq (s : Finset (Fin n)) (hs : s.card = k) (j : ℕ)
    {f : Level (n + k) D → ZMod 2} (hf : SymmetricTest f) :
    dupPull s hs ((tupleAction (n + k)).sq j D f) =
      (tupleAction n).sq j D (dupPull s hs f) := by
  funext y
  rw [tuple_sq_apply]
  simp only [dupPull, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hy : DupGood s y.val
  · rw [dite_eq_left hy, sum_reaches_eq_sum_dupFixed s hs hf _
      ((dupFixed_iff s hs _).2 ⟨y, hy, rfl⟩)]
    let good := Finset.univ.filter fun x : Level n D => DupGood s x.val
    rw [← Finset.sum_subset (show good ⊆ Finset.univ from Finset.filter_subset _ _) ?_]
    · symm
      have pos (x : Level n D) (hx : x ∈ good) := (Finset.mem_filter.mp hx).2
      refine Finset.sum_bij (fun x hx => dupLevel s hs x (pos x hx)) ?_ ?_ ?_ ?_
      · exact fun x hx => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (dupFixed_iff s hs _).2 ⟨x, pos x hx, rfl⟩⟩
      · exact fun x hx z hz => dupLevel_injective s hs (pos x hx) (pos z hz)
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := (dupFixed_iff s hs z).1 (Finset.mem_filter.mp hz).2
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · intro x hx
        rw [dite_eq_left (pos x hx), reaches_dupLevel_iff hs (pos x hx) hy]
    · intro x hx h
      have hbad : ¬ DupGood s x.val := fun hg => h (Finset.mem_filter.mpr ⟨hx, hg⟩)
      simp [hbad]
  · rw [dite_eq_right hy]
    symm
    apply Finset.sum_eq_zero
    intro x _
    split
    · next h => exact dite_eq_right fun hx => hy (h.dupGood hx)
    · rfl

end HigherToposTheory.WielandUnstableSquares
