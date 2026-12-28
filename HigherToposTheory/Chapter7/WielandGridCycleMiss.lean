module

public import HigherToposTheory.Chapter7.WielandGridPathApplication

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath

variable {p q : ℕ}

/-- On an unpaired shuffle face, at least one projection misses the
corresponding coordinate of the omitted vertex. -/
theorem missed (a : Grid p q) (i : Fin (p + q + 1)) (h : flip a i = a)
    (n : ℕ) (θ : ⦋n⦌ ⟶ ⦋p + q⦌) (ht : ∀ j, θ.toOrderHom j ≠ i) :
    ¬ Function.Surjective (θ ≫ left a).toOrderHom ∨
    ¬ Function.Surjective (θ ≫ right a).toOrderHom := by
  rcases missing a i h with hl | hr
  · left
    intro hs
    obtain ⟨j, hj⟩ := hs (a.L i)
    exact hl _ (ht j) hj
  · right
    intro hs
    obtain ⟨j, hj⟩ := hs (a.R i)
    exact hr _ (ht j) hj

end HigherToposTheory.WielandTower.GridCycle
