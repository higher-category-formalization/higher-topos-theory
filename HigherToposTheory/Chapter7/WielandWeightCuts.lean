module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.WielandWeightGap
import all HigherToposTheory.Chapter7.WielandWeightFinset
import all HigherToposTheory.Chapter7.WielandWeightValid
import all HigherToposTheory.Chapter7.WielandWeightColor

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

/-- Read a good set of cuts as gaps with the two prescribed color sums. -/
private noncomputable def cuts (p i s t : ℕ) (h : s+t=p+i) (hs : s ≤ p) (ht : t ≤ p) :
    ↥(good p i s) ≃ Valid i (s-i) (t-i) := by
  have hi : i ≤ p := by omega
  refine {
    toFun := fun I => ?_
    invFun := fun g => ?_
    left_inv := ?_
    right_inv := ?_
  }
  · have hI := (Finset.mem_filter.mp I.property).2
    refine ⟨gapOfFinset I.val hI.choose, hI.choose_spec.2, ?_⟩
    have he := (card_color I.val hI.choose).symm.trans hI.choose_spec.1
    have htots := (color_total (gapOfFinset I.val hI.choose)).trans
      (gapOfFinset_sum I.val hI.choose)
    constructor <;> omega
  · have hsum := valid_total g h hs ht
    have hc := (finsetOfGap_orderEmb g.val hsum hi).2
    refine ⟨finsetOfGap g.val hsum hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, ?_⟩⟩
    rw [card_color _ hc, gap_finset g.val hsum hi hc, g.property.2.1]
    exact ⟨by omega, g.property.1⟩
  · intro I
    exact Subtype.ext (finset_gap I.val _ hi)
  · intro g
    exact Subtype.ext (gap_finset g.val (valid_total g h hs ht) hi _)

end HigherToposTheory.WielandTower.ShuffleWeight
