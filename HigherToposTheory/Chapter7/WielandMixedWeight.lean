module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import Mathlib.Data.Fintype.Powerset

/-!
# Mixed edge patterns on the square of K(ℤ/2, 1)

For the primitive test in HTT Warning 7.2.2.31, a subset of the consecutive
edges specifies where the first coordinate is one and the second is zero.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- At an interior weight, each coordinate has a zero edge, while their sum
is one on every consecutive edge. -/
theorem mixed_weight {k p : ℕ} (hp : 0 < p) (hk : p < k) (s : Finset (Fin k))
    (hs : s.card = p) (x y : (EM 1) _⦋k⦌)
    (hx : ∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = if i ∈ s then 1 else 0)
    (hy : ∀ i : Fin k, y.1.1 (SimplexCategory.mkOfSucc i) = if i ∈ s then 0 else 1) :
    (∃ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = 0) ∧
    (∃ i : Fin k, y.1.1 (SimplexCategory.mkOfSucc i) = 0) ∧
    ∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) +
      y.1.1 (SimplexCategory.mkOfSucc i) = 1 := by
  have hlt : s.card < (Finset.univ : Finset (Fin k)).card := by
    rw [hs, Finset.card_univ, Fintype.card_fin]
    exact hk
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hs.symm ▸ hp : 0 < s.card)
  refine ⟨⟨i, (hx i).trans (ite_eq_right hi)⟩, ⟨j, (hy j).trans (ite_eq_left hj)⟩, ?_⟩
  intro l
  rw [hx, hy]
  split <;> simp

/-- The number of edge patterns of weight `p` in dimension `k`. -/
theorem mixed_card (k p : ℕ) :
    Fintype.card {s : Finset (Fin k) // s.card = p} = k.choose p := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

end HigherToposTheory.WielandTower
