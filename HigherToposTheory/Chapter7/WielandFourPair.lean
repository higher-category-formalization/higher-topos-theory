module

public import HigherToposTheory.Chapter7.WielandFourLeaf

/-!
# Evaluating an inner cup product on an outer face
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {n p N s : ℕ} {m : SimplexCategory}

/-- Summing the lifted pairs of faces recovers the cup product on the face indexed by `S`. -/
theorem readPair (hs : n + n = p + s) (a b : Co n m) (β : ⦋N⦌ ⟶ m)
    (S : Face N) (h : S.card = p + 1) :
    ∑ J : Face p, pairTerm s a b β S h J = cupKFun hs a b (faceOfFinset S h ≫ β) := by
  unfold cupKFun
  apply Finset.sum_congr rfl
  intro J _
  unfold pairTerm
  split_ifs with hj
  · rw [readLeaf _ _ _ _ _ hj.2,
      readLeaf _ _ _ _ _ (card_oddFaceSet_of_card_evenFaceSet hs hj.1 hj.2)]
  · rfl

end HigherToposTheory.WielandTower.FourFace
