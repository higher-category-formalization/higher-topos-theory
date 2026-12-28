module

import HigherToposTheory.Chapter7.WielandBasisInjective
import HigherToposTheory.Chapter7.WielandBasisSum

/-!
# The two words of the degree-two shuffle

With one horizontal step, the two possible orders give distinct permutation words.
-/

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange CategoryTheory CategoryTheory.Limits SSet

example : image 2 1 = gen (word {0}) + gen (word {1}) ∧
    word ({0} : Finset (Fin 2)) ≠ word {1} := by
  have distinct : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have orders : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  refine ⟨?_, (word_injective 2).ne distinct⟩
  rw [image_sum, orders, Finset.sum_pair distinct]

end HigherToposTheory.WielandTower.ShuffleBasis
