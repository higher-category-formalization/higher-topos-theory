module

public import HigherToposTheory.Chapter7.WielandCorrectionApplication

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "v" => fiberPoint f x y hf
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)

/-- Choose additive lower classes in one grade. At degree zero relative descent
forces the lower representative to vanish, so no upper additivity is needed. -/
theorem exists_grade (m : ℕ) {I : Type} [AddCommGroup I] (g : I → (Y ⟶ EM m))
    (hg : ∀ i, (g i).app _ y = zeroVertex (ZMod 2) m)
    (hn : ∀ i, RelCylinder (.ofSimplex x) (f ≫ g i) (emZero _))
    (ha : 0 < m → ∀ i j, pointRep y (g (i+j)) (hg _) =
      pointRep y (g i) (hg _) + pointRep y (g j) (hg _)) :
    ∃ c : I → (F ⟶ EM (m - 1)), ∃ hc : ∀ i, (c i).app _ v = zeroVertex (ZMod 2) (m - 1),
      (∀ i, RelativeAction f x y hf m (g i) (c i)) ∧
      ∀ i j, pointRep v (c (i+j)) (hc _) =
        pointRep v (c i) (hc _) + pointRep v (c j) (hc _) := by
  cases m with
  | zero =>
    refine ⟨fun _ => emZero 0, fun _ => rfl, ?_, ?_⟩
    · intro i Z A u _ b _ h
      change b = emZero 0 at h
      rw [h, comp_emZero]
      exact .refl _ _
    · intro i j
      rw [pointRep_zero, zero_add]
  | succ n =>
    obtain ⟨c, hc, action, add⟩ := exists_additive f x y hf g hg hn (ha (Nat.succ_pos n))
    exact ⟨c, fun i => (hc i).1, action, add⟩

end HigherToposTheory.WielandTower.AdditiveAttachment
