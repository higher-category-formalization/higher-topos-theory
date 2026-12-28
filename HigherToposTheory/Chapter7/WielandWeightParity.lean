module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight

open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

private theorem twice (i o : ℕ) (ho : o ≤ 1) : Function.Involutive (mate i o) := by
  intro j
  apply Fin.ext
  simp only [mate]
  split_ifs <;> simp_all only <;> omega

/-- Nonfixed tuples cancel in pairs, so the fixed tuples have the same parity as all tuples. -/
private theorem parity (i o a : ℕ) (ho : o ≤ 1) :
    ((paired i o a).card : ZMod 2) = ((a + i).choose i : ZMod 2) := by
  let T := tuplesWithSum i a
  let e := (twice i o ho).toPerm
  let P := fun g : Slots i => g ∘ mate i o = g
  have inv (g : Slots i) : (g ∘ mate i o) ∘ mate i o = g :=
    funext fun j => congrArg g (twice i o ho j)
  have hz : (∑ _g ∈ T.filter (fun g => ¬ P g), (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun g _ => g ∘ mate i o) (fun _ _ => by decide)
      (fun _ hg _ => (Finset.mem_filter.mp hg).2) ?_ (fun g _ => inv g)
    intro g hg
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨mem_tuplesWithSum.mpr
      ((Equiv.sum_comp e g).trans (mem_tuplesWithSum.mp hm)),
      fun h => hn (h.symm.trans (inv g))⟩
  have h := Finset.sum_filter_add_sum_filter_not T P (fun _ => (1 : ZMod 2))
  rw [hz, add_zero] at h
  simpa [T, P, paired, card_tuplesWithSum] using h

end HigherToposTheory.WielandTower.ShuffleWeight
