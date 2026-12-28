module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.WielandWeightValid
import all HigherToposTheory.Chapter7.WielandWeightSum
import all HigherToposTheory.Chapter7.WielandWeightFixed
import all HigherToposTheory.Chapter7.WielandWeightRestore
import all HigherToposTheory.Chapter7.WielandWeightLeft
import all HigherToposTheory.Chapter7.WielandWeightRight

/-!
# Splitting alternating gaps into paired slots

Each interior gap splits equally between its two adjacent slots.
The two colors can have different totals.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open ClassifyingSteenrod SimplicialSteenrod SimplicialEilenbergMacLane

private noncomputable def slots (i a b : ℕ) :
    Valid i a b ≃ ↥(paired i 0 a ×ˢ paired i 1 b) where
  toFun g := ⟨(takeSlots g.val 0, takeSlots g.val 1), by
    obtain ⟨h, ha, hb⟩ := g.property
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_tuplesWithSum.mpr ((slots_sum _ h 0 (by decide)).trans ha),
        slots_fixed _ 0 (by decide)⟩,
       Finset.mem_filter.mpr ⟨mem_tuplesWithSum.mpr ((slots_sum _ h 1 (by decide)).trans hb),
        slots_fixed _ 1 (by decide)⟩⟩⟩
  invFun z := ⟨restore z.val.1 z.val.2, by
    have hz := z.property
    simp only [Finset.mem_product, paired, Finset.mem_filter, mem_tuplesWithSum] at hz
    have h := restore_interior z.val.1 z.val.2
    refine ⟨h, ?_, ?_⟩
    · rw [← slots_sum _ h 0 (by decide), slots_left _ _ hz.1.2]
      exact hz.1.1
    · rw [← slots_sum _ h 1 (by decide), slots_right _ _ hz.2.2]
      exact hz.2.1⟩
  left_inv g := Subtype.ext (restore_slots g.val g.property.1)
  right_inv z := by
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp z.property
    exact Subtype.ext (Prod.ext (slots_left _ _ (Finset.mem_filter.mp hu).2)
      (slots_right _ _ (Finset.mem_filter.mp hv).2))

end HigherToposTheory.WielandTower.ShuffleWeight
