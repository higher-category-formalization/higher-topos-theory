module

public import HigherToposTheory.Chapter7.WielandDesuspension
public import HigherToposTheory.Chapter7.WielandLoopCoefficientFaithful
public import HigherToposTheory.Chapter7.WielandLoopPullback
public import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Reading a desuspension on the cyclic nerve

The choice of lower cocycle need only match a loop up to a cylinder
relative to its sides. On the cyclic nerve this determines its coefficient.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane ClassifyingSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- A test map whose induced loop has a prescribed coefficient reads that
coefficient on any pointed desuspension. -/
theorem Desuspends.eval {m : ℕ} {H : X ⊗ Δ[1] ⟶ EM m} {c : X ⟶ EM (m - 1)}
    (h : Desuspends x m H c) (hc : c.app _ x = zeroVertex (ZMod 2) (m - 1))
    (a : B2 ⟶ X) (ha : a.app _ b2 = x) (b : {z : ZMod 2 // m - 1 = 0 → z = 0})
    (hb : RelCylinder (loopSides b2) (a ▷ Δ[1] ≫ H) (cyclicLoopCoordinate m b)) :
    evalAlt (a ≫ c) = b.val := by
  cases m with
  | zero =>
    change c = emZero 0 at h
    rw [h, comp_emZero, b.property rfl]
    rfl
  | succ n =>
    change RelCylinder (loopSides x) H (loopCoboundary c) at h
    have he := h.precomp_loopSides a ha
    rw [comp_loopCoboundary] at he
    exact evalAlt_of_loopCoboundary (a ≫ c) ((congrArg (c.app _) ha).trans hc) b
      (he.symm_kan.trans_kan hb)

end HigherToposTheory.WielandTower
