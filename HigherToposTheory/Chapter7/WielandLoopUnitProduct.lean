module

public import HigherToposTheory.Chapter7.WielandLoopProduct
public import HigherToposTheory.Chapter7.WielandLoopRepresent
public import HigherToposTheory.Chapter7.WielandLoopUnitCoordinate

/-!
# From a shifted cocycle product to the based loops of the original product

For the comparison in the Wieland tower, assemble the coordinate cylinders
before passing to pointed homotopy classes. The shift uses truncated subtraction.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

variable {ι : Type} (d : ι → ℕ)

/-- The product cylinder fixes both ends and the entire edge over the zero tuple. -/
theorem loopUnit_isLoopAt :
    IsLoopAt (gemPoint (fun i => d i - 1)) (gemPoint d)
      (gemLift d fun i => gemProjection (fun j => d j - 1) i ▷ Δ[1] ≫
        loopUnitCoordinate (d i)) := by
  apply isLoopAt_gemLift
  intro i
  obtain ⟨h₀, h₁, hp⟩ := loopUnitCoordinate_loop (d i)
  refine ⟨?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, h₀, comp_const]
  · rw [ι₁_comp_assoc, h₁, comp_const]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hp

/-- The pointed family of loops determined by the shifted product projections. -/
def loopUnit : gem (fun i => d i - 1) ⟶ loopFiber (gemPoint d) :=
  loopOfCylinder _ _ (loopUnit_isLoopAt d).1 (loopUnit_isLoopAt d).2.1

theorem loopUnit_point :
    (loopUnit d).app _ (gemPoint (fun i => d i - 1)) = loopPoint (gemPoint d) :=
  loopOfCylinder_point _ _ (loopUnit_isLoopAt d).1 (loopUnit_isLoopAt d).2.1 _
    (loopUnit_isLoopAt d).2.2

theorem loopUnit_eval (i : ι) :
    loopUnit d ▷ Δ[1] ≫ loopEval (gemPoint d) ≫ gemProjection d i =
      gemProjection (fun j => d j - 1) i ▷ Δ[1] ≫ loopUnitCoordinate (d i) := by
  rw [← Category.assoc, loopUnit, loopOfCylinder_eval, gemLift_projection]

end HigherToposTheory.WielandTower
