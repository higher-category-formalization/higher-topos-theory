module

public import HigherToposTheory.Chapter7.WielandBoundaryPair

public section

namespace HigherToposTheory.WielandTower.GridPartition

/-- In a mod-two sum invariant under an involution, only fixed points contribute. -/
theorem sum_fixed {I : Type} [Fintype I] (f : I → ZMod 2) (s : I → I)
    (hi : Function.Involutive s) (he : ∀ i, f (s i) = f i)
    [DecidablePred (fun i => s i = i)] :
    ∑ i, f i = ∑ i : {i // s i = i}, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => s i = i) f]
  let t : {i // s i ≠ i} → {i // s i ≠ i} :=
    fun i => ⟨s i.val, fun h => i.property (hi.injective h)⟩
  have hz : ∑ i : {i // s i ≠ i}, f i.val = 0 :=
    boundary_pair (fun i => f i.val) t (fun i => Subtype.ext (hi i.val))
      (fun i => he i.val) (fun i h => (i.property (congrArg Subtype.val h)).elim)
  rw [hz, add_zero]

end HigherToposTheory.WielandTower.GridPartition
