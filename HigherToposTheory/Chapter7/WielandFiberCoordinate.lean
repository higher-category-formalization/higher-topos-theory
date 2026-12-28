module

public import HigherToposTheory.Chapter7.WielandDesuspension
public import HigherToposTheory.Chapter7.WielandFiberCorrection
public import HigherToposTheory.Chapter7.WielandGEM

/-!
# Attaching coordinates on the Wieland mapping fiber

A pointed nullhomotopy of the composite gives a corrected loop on the
mapping fiber. We retain that loop when desuspending so that the action
on the loop inclusion can be read off before passing to homotopy classes.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- Desuspend the corrected loop, retaining its exact restriction over the basepoint. -/
theorem exists_fiber_coordinate {m : ℕ} (g : Y ⟶ EM m)
    (hg : g.app _ y = zeroVertex (ZMod 2) m)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (emZero m)) :
    ∃ c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM (m - 1),
      c.app _ (fiberPoint f x y hf) = zeroVertex (ZMod 2) (m - 1) ∧
      ∃ H, Desuspends (fiberPoint f x y hf) m H c ∧
        loopInclusion f x y hf ▷ Δ[1] ≫ H = loopEval y ≫ g := by
  obtain ⟨H, hH, hres⟩ := exists_fiber_loop f x y hf g hg h
  obtain ⟨c, hc, hd⟩ := exists_desuspension (fiberPoint f x y hf) m H hH
  exact ⟨c, hc, H, hd, hres⟩

/-- Project a single pointed nullhomotopy to obtain all attaching coordinates,
including the factors whose degrees truncate to zero. -/
theorem exists_fiber_coordinates {ι : Type} (d : ι → ℕ) (g : Y ⟶ gem d)
    (hg : g.app _ y = gemPoint d)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint d))) :
    ∀ i, ∃ c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM (d i - 1),
      c.app _ (fiberPoint f x y hf) = zeroVertex (ZMod 2) (d i - 1) ∧
      ∃ H, Desuspends (fiberPoint f x y hf) (d i) H c ∧
        loopInclusion f x y hf ▷ Δ[1] ≫ H = loopEval y ≫ g ≫ gemProjection d i := by
  intro i
  apply exists_fiber_coordinate f x y hf (g ≫ gemProjection d i)
  · change (gemProjection d i).app _ (g.app _ y) = _
    rw [hg]
    rfl
  · have hi := h.postcomp (gemProjection d i)
    rw [Category.assoc, SSet.const_comp] at hi
    exact hi

end HigherToposTheory.WielandTower
