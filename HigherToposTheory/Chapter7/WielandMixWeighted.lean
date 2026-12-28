module

public import HigherToposTheory.Chapter7.WielandMixIndex

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {p q n b : ℕ}

/-- Retain the mixed pairs with odd binomial coefficient product.
Filtering before mapping preserves the multiplicity of the resulting pairs. -/
noncomputable def mixWeighted (h : p + q + b + 2 = 3 * n) : List (MixPair n (n + b + 1)) :=
  (Finset.univ.filter fun z : MixIndex p q n => mixIndexWeight z = 1).toList.map (mixIndexPair h)

/-- The list of mixed corrections contributes the full weighted sum over the indices. -/
theorem mixWeighted_sum (h : p + q + b + 2 = 3 * n) {m : SimplexCategory}
    (c : (⦋n⦌ ⟶ m) → ZMod 2) :
    ((mixWeighted h).map fun u => mixPairValue u c).sum =
      ∑ z : MixIndex p q n, mixIndexWeight z • mixPairValue (mixIndexPair h z) c := by
  rw [mixWeighted, List.map_map, Finset.sum_map_toList, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  funext β
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases binary (mixIndexWeight z) with hz | hz <;> simp [hz, Pi.smul_apply, smul_eq_mul]

end HigherToposTheory.WielandTower
