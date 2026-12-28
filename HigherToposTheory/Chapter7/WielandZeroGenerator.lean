module

public import HigherToposTheory.Chapter7.WielandMatrixDifferential
public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# Zero generators in the initial product

For HTT Warning 7.2.2.31, the kernel test kills the coordinate indexed by
the zero element in each degree at or above the shift. Below the shift,
the identity evaluation gives no information about the coordinate.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

variable (M : UnstableModule) (t : ℕ)

local notation "d" => coverDegrees M 0
local notation "D" => (fun i => d i - t)
local notation "y" => gemPoint D

/-- Pullback kills the class of each visible zero generator of the free cover. -/
theorem zero_generator (hy : (pointedSquares y).Adem)
    (A : (freeCover M).Hom (shiftedModule (pointedSquares y) t hy))
    (ha : ReadsPoint y d t (𝟙 _) rfl A)
    {X : SSet.{0}} {x : X _⦋0⦌} (hx : (pointedSquares x).Adem) (p : PMap x y)
    (hk : ∀ k a, (shiftedPullback p t hx hy).map k (A.map k a) = 0 ↔
      (coverMap M).map k a = 0)
    (k : ℕ) (h : t ≤ k) :
    pointRep x (p.map ≫ gemProjection D ⟨k, 0⟩)
      (congrArg ((gemProjection D ⟨k, 0⟩).app _)
        (show p.map.app _ x = y by simpa using p.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x))) =
      0 := by
  have hz := (hk k (freeGen d ⟨k, 0⟩)).mpr (freeLift_gen d M (fun i => i.2) ⟨k, 0⟩)
  exact (congrArg (pointPullLinear p (k - t)) (ha ⟨k, 0⟩ h)).trans (congrFun hz h)

end HigherToposTheory.WielandTower
