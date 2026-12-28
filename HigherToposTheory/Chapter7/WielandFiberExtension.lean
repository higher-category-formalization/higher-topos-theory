module

public import HigherToposTheory.Chapter7.WielandConnectingAction
public import HigherToposTheory.Chapter7.WielandDesuspensionRead
public import HigherToposTheory.Chapter7.WielandFiberCoordinate
public import HigherToposTheory.Chapter7.WielandLoopClassProjection
import all HigherToposTheory.Chapter7.WielandConnectingAction

/-!
# Extending the loop of a product map across a mapping fiber

Choose a pointed nullhomotopy of the composite. Coordinatewise correction
by this nullhomotopy gives a family of loops on the fiber. Desuspending
them recovers the action of the outgoing map on the connecting classes.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

variable {X Y : SSet.{0}} {ι : Type}

/-- A pointed null composite supplies an attachment whose restriction to
the connecting classes is computed by the loop of the second map. -/
theorem exists_connecting_action (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) (d : ι → ℕ) (g : Y ⟶ gem d) (hg : g.app _ y = gemPoint d)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint d)))
    {E : ι → ℕ} (hE : E = fun i => d i - 1) :
    ∃ (q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ gem E)
      (hq : q.app _ (fiberPoint f x y hf) = gemPoint E),
      ConnectingAction f x y hf d g hg q hq := by
  subst E
  choose c hc H hH hloop using exists_fiber_coordinates f x y hf d g hg h
  refine ⟨gemLift _ c, funext hc, ?_⟩
  intro l a hl i
  obtain ⟨u, rfl⟩ := l.eq_homotopyClass
  have hu : u.map.app _ b2 = loopPoint y := by
    simpa using u.map_eq_of_mem b2 (Subcomplex.mem_ofSimplex_obj b2)
  have hp := cyclicLoopClass_coordinate d y g hg u a hl i
  let w : PMap b2 (gemPoint (fun i => d i - 1)) :=
    RelativeMorphism.ofSimplex₀ ((u.map ≫ loopInclusion f x y hf) ≫ gemLift _ c) _ _
      ((congrArg ((gemLift (fun i => d i - 1) c).app _)
        ((congrArg ((loopInclusion f x y hf).app _) hu).trans
          (loopInclusion_point f x y hf))).trans (funext hc))
  refine (cyclicClassEquiv_mk _ w i).trans ?_
  change evalAlt (((u.map ≫ loopInclusion f x y hf) ≫ gemLift _ c) ≫ gemProjection _ i) = _
  rw [Category.assoc, gemLift_projection]
  apply (hH i).eval (hc i) _ ((congrArg ((loopInclusion f x y hf).app _) hu).trans
    (loopInclusion_point f x y hf)) (a i)
  rw [comp_whiskerRight, Category.assoc, hloop i]
  exact hp

end HigherToposTheory.WielandTower
