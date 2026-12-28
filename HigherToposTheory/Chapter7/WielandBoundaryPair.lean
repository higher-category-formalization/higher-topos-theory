module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

public section

namespace HigherToposTheory.WielandTower

/-- In the mixed boundary sum for HTT Warning 7.2.2.31, an involution pairs
equal contributions modulo two. Only fixed terms need to vanish separately. -/
theorem boundary_pair {α : Type} [Fintype α] (v : α → ZMod 2) (τ : α → α)
    (hi : Function.Involutive τ) (he : ∀ i, v (τ i) = v i)
    (hz : ∀ i, τ i = i → v i = 0) : ∑ i, v i = 0 := by
  refine Finset.sum_ninvolution τ ?_ (fun i => mt (hz i)) (fun _ => Finset.mem_univ _) hi
  intro i
  rw [he i, CharTwo.add_self_eq_zero]

end HigherToposTheory.WielandTower
