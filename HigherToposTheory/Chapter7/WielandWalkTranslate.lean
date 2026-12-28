module

public import HigherToposTheory.Chapter7.WielandWalkBase

/-!
# Translation of alternating shuffles
-/

@[expose] public section
open CategoryTheory

namespace HigherToposTheory.WielandTower.Walk
noncomputable section

/-- Left translation on the homogeneous simplicial model of the Klein group. -/
def translate (u : V) : E ⟶ E :=
  nerveMap (Codiscrete.functorOfFun (fun x : V => u + x))

/-- Translating a shuffle changes its starting vertex and preserves all steps. -/
theorem shuffle_translate (n p : ℕ) (u v : V) :
    shuffle n p v ≫ (SSet.normalizedChainComplexMap (translate u) R).f n =
      shuffle n p (u + v) := by
  unfold shuffle
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  unfold gen
  rw [SSet.ι_normalizedChainComplexMap_f]
  apply congrArg E.ιNormalizedChainComplex
  apply Codiscrete.equivFun.injective
  funext j
  change u + path A v j = path A (u + v) j
  exact (add_assoc u v _).symm

end
end HigherToposTheory.WielandTower.Walk
