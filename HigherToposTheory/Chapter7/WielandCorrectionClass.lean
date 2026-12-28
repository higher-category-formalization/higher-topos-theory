module

public import HigherToposTheory.Chapter7.WielandCorrectionDifference
public import HigherToposTheory.Chapter7.WielandCorrectionPull
public import HigherToposTheory.Chapter7.WielandCorrectionRelative

/-!
# Realizing a prescribed corrected class

For HTT Warning 7.2.2.31, the corrected classes for a fixed upper map form
a coset of the image of pointed pullback along the mapping fiber projection.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open AdditiveAttachment WielandUnstableSquares WielandUnstableSquares.TensorResolution
  SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "v" => fiberPoint f x y hf
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)

/-- A prescribed class is realized with the same upper map and relative action
exactly when its difference from the given correction comes from the base. -/
theorem corrected_class_iff {m : ℕ} {g : Y ⟶ EM (m+1)} {c : F ⟶ EM m}
    (hg : g.app _ y = zeroVertex (ZMod 2) (m+1)) (a : Corrected f x y hf g c)
    (u : PointH v m) :
    (∃ b : F ⟶ EM m, ∃ hb : Corrected f x y hf g b,
      RelativeAction f x y hf (m+1) g b ∧ pointRep v b hb.1 = u) ↔
      pointRep v c a.1 - u ∈ LinearMap.range (basePull f x y hf m) := by
  constructor
  · rintro ⟨b, hb, _, rfl⟩
    obtain ⟨d, hd, e⟩ := Corrected.difference f x y hf a hb hg hg rfl
    exact ⟨pointRep x d hd, (basePull_rep f x y hf d hd).trans e.symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb, e⟩ := Corrected.translate f x y hf a (-z)
    refine ⟨b, hb, Corrected.relative f x y hf hb hg, ?_⟩
    rw [e, map_neg, hz, ← sub_eq_add_neg, sub_sub_cancel]

end HigherToposTheory.WielandTower
