module

public import HigherToposTheory.Chapter7.WielandLoopMap

/-!
# Evaluating the path coordinate of a Wieland mapping fiber

For the attaching map in the tower argument of HTT Warning 7.2.2.31, the path
coordinate gives a canonical nullhomotopy of the projection followed by `f`.
It fixes the chosen fiber point and restricts to evaluation on based loops.
-/

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- Evaluate the path from the image of the projected simplex to `y`. -/
noncomputable def fiberEval : fiberOf f y (pathStart Y) (pathEnd Y) ⊗ Δ[1] ⟶ Y :=
  uncPath (fiberPath f y (pathStart Y) (pathEnd Y))

/-- The initial endpoint recovers the composite with the fiber projection. -/
@[reassoc]
theorem ι₀_fiberEval :
    ι₀ ≫ fiberEval f y = fiberProj f y (pathStart Y) (pathEnd Y) ≫ f := by
  rw [fiberEval, ι₀_uncPath, fiberPath_start]

/-- The final endpoint is constant at the chosen vertex. -/
@[reassoc]
theorem ι₁_fiberEval : ι₁ ≫ fiberEval f y = SSet.const y := by
  rw [fiberEval, ι₁_uncPath, fiberPath_end]

/-- On the included loops, the path coordinate evaluates the loop itself. -/
@[reassoc]
theorem loopInclusion_fiberEval :
    loopInclusion f x y hf ▷ Δ[1] ≫ fiberEval f y = loopEval y := by
  rw [fiberEval, ← uncPath_comp, loopInclusion_path, loopEval]

/-- The path at the chosen point of the fiber is stationary throughout the interval. -/
@[reassoc]
theorem fiberPoint_fiberEval :
    lift (SSet.const (fiberPoint f x y hf)) (𝟙 (Δ[1] : SSet.{0})) ≫ fiberEval f y =
      SSet.const y := by
  have h : (SSet.const (fiberPoint f x y hf) : Δ[1] ⟶ _) ▷ Δ[1] ≫ fiberEval f y =
      SSet.const y := by
    rw [fiberEval, ← uncPath_comp, const_comp, fiberPath_fiberPoint, uncPath_const]
  simpa only [lift_whiskerRight_assoc, comp_const] using
    congrArg (lift (𝟙 (Δ[1] : SSet.{0})) (𝟙 _) ≫ ·) h

end HigherToposTheory.WielandTower
