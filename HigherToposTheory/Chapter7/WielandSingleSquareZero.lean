module

public import HigherToposTheory.Chapter7.WielandFreeCover
public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# Positive squares of the single projected class

For the first projection in the tower for HTT Warning 7.2.2.31, the kernel
test transfers vanishing of squares from the input module to the pullback
of the fundamental class.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SimplicialEilenbergMacLane SimplicialSteenrod

variable (M : UnstableModule)
local notation "d" => (fun i : Σ k, M.grade k => Sigma.fst i)

/-- Every positive square of the projected class vanishes when the input
has just one nonzero homogeneous element. -/
theorem positive_square_zero (hy : (pointedSquares (gemPoint d)).Adem)
    (A : (freeCover M).Hom (shiftedModule (pointedSquares (gemPoint d)) 0 hy))
    (ha : ReadsPoint (gemPoint d) d 0 (𝟙 _) rfl A)
    {X : SSet.{0}} {x : X _⦋0⦌} (hx : (pointedSquares x).Adem) (p : PMap x (gemPoint d))
    (hk : ∀ k a, (shiftedPullback p 0 hx hy).map k (A.map k a) = 0 ↔
      (coverMap M).map k a = 0)
    (i : Σ k, M.grade k) (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, M.grade k, j.2 ≠ 0 → j = i) :
    ∀ j, 0 < j → pointSqLinear x j i.1 (pointRep x (p.map ≫ gemProjection d i)
      (congrArg ((gemProjection d i).app _)
        (show p.map.app _ x = gemPoint d by
          simpa using p.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)))) = 0 := by
  intro j hj
  have hs : M.sq j i.1 i.2 = 0 := by
    by_contra h
    have single : ∃! a : Σ k, M.grade k, a.2 ≠ 0 := ⟨i, hi, hu⟩
    have he : (⟨i.1 + j, M.sq j i.1 i.2⟩ : Σ k, M.grade k) = i := single.unique h hi
    exact (Nat.ne_of_gt (Nat.lt_add_of_pos_right hj)) (congrArg Sigma.fst he)
  have hz := (hk (i.1 + j) ((freeCover M).sq j i.1 (freeGen d i))).mpr (by
    rw [(coverMap M).comm_sq]
    exact (congrArg (M.sq j i.1) (freeLift_gen d M (fun a => a.2) i)).trans hs)
  rw [A.comm_sq, (shiftedPullback p 0 hx hy).comm_sq] at hz
  exact (congrArg (pointSqLinear x j i.1)
    (congrArg (pointPullLinear p i.1) (ha i (Nat.zero_le _)))).trans
    (congrFun hz (Nat.zero_le _))

end HigherToposTheory.WielandTower
