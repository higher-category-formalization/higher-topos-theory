module

public import HigherToposTheory.Chapter7.WielandWalkInvolution
public import HigherToposTheory.Chapter7.WielandWalkSame
public import HigherToposTheory.Chapter7.WielandWalkSwap

public section

namespace HigherToposTheory.WielandTower.Walk

/-- At a fixed interior vertex, swapping the adjacent steps pairs equal faces
in characteristic two. Fixed shuffles have a degenerate face. -/
theorem interior (n p : ℕ) (v : V) (i : Fin n) :
    ∑ A ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard p,
      gen (path A v ∘ i.succ.castSucc.succAbove) = 0 := by
  refine Finset.sum_involution (fun A _ => A.map (Equiv.swap i.castSucc i.succ).toEmbedding)
    ?_ ?_ ?_ ?_
  · intro A _
    rw [swap_path]
    exact ZModModule.add_self _
  · intro A _ hne hfix
    exact hne (same_zero A v i (swap_fixed A i hfix))
  · intro A hA
    simpa only [Finset.mem_powersetCard_univ, Finset.card_map] using hA
  · intro A _
    exact swap_twice A i

end HigherToposTheory.WielandTower.Walk

namespace HigherToposTheory.WielandTower

export Walk (interior)

end HigherToposTheory.WielandTower
