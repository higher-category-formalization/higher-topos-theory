module

public import HigherToposTheory.Chapter7.WielandDuplicateLevel
public import HigherToposTheory.Chapter7.WielandSubsetSum
import Mathlib.Data.Fintype.EquivFin

/-!
# Duplicating labels in two consecutive blocks

For the prime-two tensor calculation in the Wieland example, duplicating
each block separately puts the extra labels in a different order. Compare
the multiplicities of each height so symmetric tests can ignore that order.
-/

namespace HigherToposTheory.WielandUnstableSquares

private theorem sum_dupValues {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (x : Fin n → ℕ) (w : ℕ → ℕ) :
    ∑ r, w (dupValues s hs x r) =
      ∑ r, (w (if r ∈ s then x r - 1 else x r) + if r ∈ s then w (x r - 1) else 0) := by
  rw [Fin.sum_univ_add, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [dupValues_castAdd, dupValues_natAdd]
  congr 1
  exact (Finset.sum_map _ (s.orderEmbOfFin hs).toEmbedding (fun r => w (x r - 1))).symm.trans
    (by rw [Finset.map_orderEmbOfFin_univ])

/-- Duplicating before or after concatenation agrees up to relabelling. -/
public theorem dupValues_join_perm {a b i j k : ℕ} (u : Finset (Fin a)) (v : Finset (Fin b))
    (hu : u.card = i) (hv : v.card = j) (hs : (joinSubset u v).card = k)
    (x : Fin a → ℕ) (y : Fin b → ℕ) :
    ∃ σ : Fin (a + i + (b + j)) ≃ Fin (a + b + k),
      Fin.append (dupValues u hu x) (dupValues v hv y) =
        dupValues (joinSubset u v) hs (Fin.append x y) ∘ σ := by
  let f := Fin.append (dupValues u hu x) (dupValues v hv y)
  let g := dupValues (joinSubset u v) hs (Fin.append x y)
  suffices he : ∀ t, Fintype.card {r // f r = t} = Fintype.card {r // g r = t} by
    let e := fun t => Fintype.equivOfCardEq (he t)
    exact ⟨Equiv.ofFiberEquiv e, funext fun r => (Equiv.ofFiberEquiv_map e r).symm⟩
  intro t
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  let w := fun z : ℕ => if z = t then 1 else 0
  change ∑ r, w (f r) = ∑ r, w (g r)
  unfold f g
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, sum_dupValues]
  rw [Fin.sum_univ_add]
  simp only [castAdd_mem_joinSubset, natAdd_mem_joinSubset, Fin.append_left, Fin.append_right]

end HigherToposTheory.WielandUnstableSquares
