module

public import HigherToposTheory.Chapter7.WielandCorrectionBase

/-!
# Comparing corrected coordinates on the mapping fiber

For HTT Warning 7.2.2.31, the class of a correction modulo pullbacks
depends only on the pointed class of the upper coordinate.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "P" => fiberProj f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)

/-- Corrections of equal pointed classes differ by the pullback of a pointed base class. -/
theorem Corrected.difference {m : ℕ} {g g' : Y ⟶ EM (m+1)} {c c' : F ⟶ EM m}
    (a : Corrected f x y hf g c) (a' : Corrected f x y hf g' c')
    (hg : g.app _ y = zeroVertex (ZMod 2) (m+1))
    (hg' : g'.app _ y = zeroVertex (ZMod 2) (m+1))
    (h : pointRep y g hg = pointRep y g' hg') :
    ∃ b : X ⟶ EM m, ∃ hb : b.app _ x = zeroVertex (ZMod 2) m,
      pointRep v c a.1 - pointRep v c' a'.1 =
        pointRep v (P ≫ b) ((congrArg (b.app _) (fiberProj_fiberPoint f x y hf)).trans hb) := by
  -- On pointed mod-two classes, subtraction is definitionally addition.
  obtain ⟨b, hb, he⟩ := (a.add a').pullback (emAdd_point hg hg') (by
    rw [pointRep_add _ _ hg _ hg']
    exact sub_eq_zero.mpr h)
  rw [pointRep_add _ _ a.1 _ a'.1] at he
  exact ⟨b, hb, he⟩

end HigherToposTheory.WielandTower.AdditiveAttachment
