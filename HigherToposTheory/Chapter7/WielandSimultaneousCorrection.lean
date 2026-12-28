module

public import HigherToposTheory.Chapter7.WielandSquareQuotient
public import HigherToposTheory.Chapter7.WielandSquareExtension
public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# Simultaneous correction of a shifted family

For HTT Warning 7.2.2.31, take pointed pullback along the projection of
a mapping fiber. The tests below also apply to any pointed map. The
degreewise test puts each relation in the image. To correct all squares at
once, the preimages must come from a single map on the free cover.
-/

public section

open SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} (f : PMap x y)
    (t : ℕ) (hx : (pointedSquares x).Adem) (hy : (pointedSquares y).Adem)
    (M : UnstableModule)

local notation "B" => shiftedModule (pointedSquares x) t hx
local notation "A" => shiftedModule (pointedSquares y) t hy
local notation "p" => shiftedPullback f t hx hy
local notation "d" => (fun j : Σ k, M.grade k => Sigma.fst j)

include hy in
/-- Only visible outputs need testing. This includes squares crossing the cutoff. -/
theorem square_relations_of_visible (v : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k)
    (h : ∀ i k a, ∀ e : t ≤ k + i,
      (v (k + i) (M.sq i k a) - (B).sq i k (v k a)) e ∈
        LinearMap.range (pointPullLinear f (k + i - t))) :
    ∀ k z, ∀ e : t ≤ k,
      (freeLift d B (fun j => v j.1 j.2)).map k ((kerIn (coverMap M)).map k z) e ∈
        LinearMap.range (pointPullLinear f (k - t)) := by
  intro k z
  apply (shiftedPullback_range_iff f t hx hy k _).mp
  apply (square_defect_iff_kernel p v).mp _ k z
  exact fun i n a => (shiftedPullback_range_iff f t hx hy _ _).mpr (h i n a)

/-- The obstruction to a single square-compatible choice is the extension
of the prescribed relation values through pointed pullback. -/
theorem simultaneous_correction_iff (v : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k) :
    (∃ G : M.Hom B, ∀ k a, ∀ e : t ≤ k,
      (v k a - G.map k a) e ∈ LinearMap.range (pointPullLinear f (k - t))) ↔
    (∃ E : (freeCover M).Hom A, ∀ k z,
      (p).map k (E.map k ((kerIn (coverMap M)).map k z)) =
        (freeLift d B (fun j => v j.1 j.2)).map k ((kerIn (coverMap M)).map k z)) := by
  rw [← square_correction_iff_extension p v]
  exact exists_congr fun G => forall_congr' fun k => forall_congr' fun a =>
    (shiftedPullback_range_iff f t hx hy k (v k a - G.map k a)).symm

end HigherToposTheory.WielandTower
