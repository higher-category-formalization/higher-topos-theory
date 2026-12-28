module

public import HigherToposTheory.Chapter7.WielandLiftLimitData

/-!
# The cocycle test for simultaneous lifting

For the syzygies used in the tower for HTT Warning 7.2.2.31, the boundary
test detects a common lift for the very family used to compute the cocycle.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ActualRange

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (N : UnstableModule) (s : ℕ)

local notation "v" => fiberPoint f x y hf
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) v x (fiberProj_fiberPoint f x y hf)
local notation "P" => shiftedPullback π (t + 1) (pointedSquares_adem v) (pointedSquares_adem x)
local notation "B" => shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)
local notation "U" => syzygy N s
local notation "R" => projectiveResolution N
local notation "d" => (fun j : Σ k, (U).grade k => Sigma.fst j)

/-- The relation values of the corrected family define a cocycle in the image
of base pullback. Its being a boundary detects simultaneous lifting of `V`. -/
theorem exists_lift_cocycle
    (p : ∀ k, (U).grade k → (Y ⟶ EM (k - (t + 1) + 1))) (L : (U).Hom C)
    (V : ∀ k, (U).grade k →ₗ[ZMod 2] (B).grade k)
    (h : Inputs f x y t U p L) (hc : Corrects f x y hf t U p V) :
    ∃ z : ((R).P (s + 1)).Hom (kerObj (quotientMap P)),
      (∀ k a, (kerIn (quotientMap P)).map k (z.map k a) =
        (freeLift d B (fun j => V j.1 j.2)).map k (((R).d s).map k a)) ∧
      (R).Cycle (s + 1) z ∧ ((R).Boundary (s + 1) z ↔ Lifts f x y hf t U V) := by
  have hs := (relations f x y hf t U p L V h hc).2
  obtain ⟨hp, hread⟩ := h
  obtain ⟨z, hz, hcycle, hb⟩ := corrected_obstruction f x y hf t N s (pointedSquares_adem y)
    (pointedSquares_adem v) (pointedSquares_adem x) L V p hp (fun k a e => (hread k a e).2) hc
  exact ⟨z, hz, hcycle, hb.trans hs⟩

/-- It suffices to kill cocycles with the prescribed relation values for
families passing the stage test. -/
theorem canLift_of_boundary
    (h : ∀ (g : Y ⟶ gem (fun j : Σ k, (U).grade k => j.1 - t))
      (p : ∀ k, (U).grade k → (Y ⟶ EM (k - (t + 1) + 1))) (L : (U).Hom C)
      (V : ∀ k, (U).grade k →ₗ[ZMod 2] (B).grade k),
      Projects t U p g → Inputs f x y t U p L → Corrects f x y hf t U p V →
      InRange f x y hf t U V →
      ∀ z : ((R).P (s + 1)).Hom (kerObj (quotientMap P)),
        (∀ k a, (kerIn (quotientMap P)).map k (z.map k a) =
          (freeLift d B (fun j => V j.1 j.2)).map k (((R).d s).map k a)) →
        (R).Cycle (s + 1) z → (R).Boundary (s + 1) z) :
    CanLift f x y hf t U := by
  intro g p L V hg hi hc hr
  obtain ⟨z, hz, hcycle, hb⟩ := exists_lift_cocycle f x y hf t N s p L V hi hc
  exact hb.mp (h g p L V hg hi hc hr z hz hcycle)

end HigherToposTheory.WielandTower.LiftLimit
