module

public import HigherToposTheory.Chapter7.WielandWalkBase

/-!
# Transposing the two alternating directions

Exchanging coordinates exchanges horizontal and vertical moves at every
prefix of a walk. Complementation therefore reindexes the shuffle sum.
-/

open CategoryTheory

namespace HigherToposTheory.WielandTower.Walk

private theorem transpose_path {n : ℕ} (A : Finset (Fin n)) (v : V) :
    Prod.swap ∘ path A v = path Aᶜ v.swap := by
  funext j
  change AddEquiv.prodComm (path A v j) = _
  unfold path
  rw [map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [step, h]

/-- The normalized chain map interchanging the factors sends a shuffle
with `p` horizontal steps to one with `n - p` horizontal steps. -/
public theorem shuffle_transpose (n p : ℕ) (v : V) (hp : p ≤ n) :
    shuffle n p v ≫
      (SSet.normalizedChainComplexMap (nerveMap (Codiscrete.functorOfFun Prod.swap)) R).f n =
        shuffle n (n - p) v.swap := by
  unfold shuffle
  rw [Preadditive.sum_comp]
  refine Finset.sum_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) ?_ ?_
    (fun A _ => compl_compl A) (fun A _ => compl_compl A) ?_
  · intro A hA
    simp [Finset.mem_powersetCard, Finset.card_compl, (Finset.mem_powersetCard.mp hA).2]
  · intro A hA
    simp [Finset.mem_powersetCard, Finset.card_compl, (Finset.mem_powersetCard.mp hA).2,
      Nat.sub_sub_self hp]
  · intro A _
    rw [← transpose_path]
    unfold gen
    rw [SSet.ι_normalizedChainComplexMap_f]
    rfl

end HigherToposTheory.WielandTower.Walk
