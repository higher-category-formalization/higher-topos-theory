module

public import HigherToposTheory.Chapter7.WielandLoopEvaluate
public import HigherToposTheory.Chapter7.WielandPointCylinder
import HigherToposTheory.Chapter7.WielandLoopRepresent
import HigherToposTheory.Chapter7.WielandLoopShuffle

/-!
# Relative homotopies of evaluated loops

In the tower argument for HTT Warning 7.2.2.31, the cocycle comparison
produces a homotopy relative to the three sides of a loop cylinder.
Interchanging the two interval factors makes the loop parameter the last
coordinate, so we can curry the homotopy into the loop fiber.
-/

public section

open CategoryTheory Simplicial MonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌}

/-- A homotopy of evaluated loops fixing both ends and the basepoint path
identifies the original pointed homotopy classes. -/
theorem homotopyClass_eq_of_loopSides (f g : PMap x (loopPoint y))
    (h : RelCylinder (loopSides x) (f.map ▷ Δ[1] ≫ loopEval y)
      (g.map ▷ Δ[1] ≫ loopEval y)) : f.homotopyClass = g.homotopyClass := by
  suffices hfg : RelCylinder (.ofSimplex x) f.map g.map by
    obtain ⟨H⟩ := (RelCylinder.iff_homotopy f g).mp hfg
    exact H.eq
  obtain ⟨T, h₀, h₁, hA⟩ := h
  obtain ⟨e₀, e₁, hp, hf, hg⟩ := loopShuffle_spec (isLoopAt_loopEval x y f) h₀ h₁ hA
  refine (relCylinder_ofSimplex_iff x _ _).mpr
    ⟨loopOfCylinder y (loopShuffle X ≫ T) e₀ e₁, ?_, ?_, ?_⟩
  · apply loopOfCylinder_ext y
    rw [comp_whiskerRight, Category.assoc, loopOfCylinder_eval, hf]
  · apply loopOfCylinder_ext y
    rw [comp_whiskerRight, Category.assoc, loopOfCylinder_eval, hg]
  · have hx : f.map.app _ x = loopPoint y := by
      simpa using f.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)
    rw [hx]
    apply loopOfCylinder_ext y
    rw [comp_whiskerRight, Category.assoc, loopOfCylinder_eval, hp, const_loopEval]

end HigherToposTheory.WielandTower
