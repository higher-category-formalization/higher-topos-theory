module

import HigherToposTheory.Chapter7.WielandWeightBase
import HigherToposTheory.Chapter7.CyclicNerveSquares
import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.WielandSignedExpandA

/-!
# Unequal degrees in the alternating cup-one sum

For degrees one and `p`, the contributing overlaps are the consecutive pairs
of vertices of the identity simplex. Summing over both initial bits counts
each pair once, so two pairs cancel in degree two and three give one in degree three.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight

open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

-- Read the index of each vertex from its rank to avoid reducing the sorted face.
private lemma alt_face {p s : ℕ} (x : ZMod 2) (S : Finset (Fin (p + 1))) (h : S.card = s + 1) :
    alt p s x (faceOfFinset S h) =
      if ∀ v ∈ S, (v.val : ZMod 2) = x + (rankBefore S v : ZMod 2) then 1 else 0 := by
  unfold alt
  congr 1
  apply propext
  constructor
  · intro ha v hv
    have hmem : v ∈ Set.range (S.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    obtain ⟨j, rfl⟩ := hmem
    rw [rankBefore_orderEmbOfFin]
    exact ha j
  · intro ha j
    have hj := ha _ (S.orderEmbOfFin_mem h j)
    rw [rankBefore_orderEmbOfFin] at hj
    exact hj

private theorem cupOne_one_two : (∑ x : ZMod 2, ∑ y : ZMod 2,
    cupKFun (N := 2) (k := 1) (by rfl) (alt 2 1 x) (alt 2 2 y) (𝟙 ⦋2⦌)) = 0 := by
  simp only [cupKFun, Category.comp_id, alt_face]
  decide +kernel

private theorem cupOne_one_three : (∑ x : ZMod 2, ∑ y : ZMod 2,
    cupKFun (N := 3) (k := 1) (by rfl) (alt 3 1 x) (alt 3 3 y) (𝟙 ⦋3⦌)) = 1 := by
  simp only [cupKFun, Category.comp_id, alt_face]
  decide +kernel

end HigherToposTheory.WielandTower.ShuffleWeight
