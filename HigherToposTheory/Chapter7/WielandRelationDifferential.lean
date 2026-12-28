module

public import HigherToposTheory.Chapter7.WielandProjectiveResolution

/-!
# Testing syzygy relations on the differential

For HTT Warning 7.2.2.31, both image membership and equality with a fixed
correction can be tested on the differential of the free resolution.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- The next free cover maps onto the entire syzygy in each degree. -/
theorem relation_forall_iff (M : UnstableModule) (s : ℕ)
    (P : ∀ k, (freeCover (syzygy M s)).grade k → Prop) :
    (∀ k x, P k (((projectiveResolution M).d s).map k x)) ↔
      ∀ k z, P k ((kerIn (coverMap (syzygy M s))).map k z) := by
  refine forall_congr' fun k => ?_
  exact ((coverMap_onto (syzygy M (s + 1)) k).forall
    (p := fun z => P k ((kerIn (coverMap (syzygy M s))).map k z))).symm

end HigherToposTheory.WielandUnstableSquares.TensorResolution
