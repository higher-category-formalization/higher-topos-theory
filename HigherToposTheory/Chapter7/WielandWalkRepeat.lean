module

public import HigherToposTheory.Chapter7.WielandWalkBase

/-!
# Repeated vertices in normalized shuffle chains

Deleting the middle vertex of a two-step return leaves adjacent equal vertices.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower
namespace Walk

/-- An adjacent repetition exhibits a degeneracy, which vanishes in normalized chains. -/
theorem repeat_zero {n : ℕ} (x : Fin (n+2) → V) (i : Fin (n+1))
    (h : x i.castSucc = x i.succ) : gen x = 0 := by
  apply SSet.ιNormalizedChainComplex_eq_zero
  let y := Codiscrete.equivFun.symm (x ∘ i.castSucc.succAbove)
  have e : Codiscrete.equivFun.symm x = E.σ i y := by
    apply Codiscrete.equivFun.injective
    funext j
    change x j = x (i.castSucc.succAbove (i.predAbove j))
    by_cases hj : j = i.castSucc
    · rw [hj, Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, h]
    rw [Fin.succAbove_predAbove hj]
  rw [e]
  exact E.σ_mem_degenerate i y

/-- Deleting the vertex between equal vertices gives a zero face. -/
theorem skip_repeat {n : ℕ} (x : Fin (n+2) → V) (i : Fin n)
    (h : x i.castSucc.castSucc = x i.succ.succ) :
    gen (x ∘ i.succ.castSucc.succAbove) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply repeat_zero _ i
    rw [Function.comp_apply, Function.comp_apply,
      Fin.succAbove_castSucc_of_lt _ _ Fin.castSucc_lt_succ, Fin.succAbove_castSucc_self]
    exact h

end Walk

export Walk (repeat_zero skip_repeat)

end HigherToposTheory.WielandTower
