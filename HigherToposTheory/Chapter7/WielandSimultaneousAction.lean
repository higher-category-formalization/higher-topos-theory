module

public import HigherToposTheory.Chapter7.WielandConnectingAction
public import HigherToposTheory.Chapter7.WielandLoopClassProjection
public import HigherToposTheory.Chapter7.WielandRelativeCyclicRead
import all HigherToposTheory.Chapter7.WielandConnectingAction

/-!
# Connecting action of a relative attachment

For HTT Warning 7.2.2.31, the same attachment that acts on relative
families of loops also reads the cyclic coefficients of connecting classes.
-/

public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

variable {X Y : SSet.{0}} {ι : Type}

/-- Read the connecting action of the given attachment coordinate by coordinate. -/
theorem connectingAction_of_relativeAction (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) (d : ι → ℕ) (g : Y ⟶ gem d) (hg : g.app _ y = gemPoint d)
    (q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ gem (fun i => d i - 1))
    (hq : q.app _ (fiberPoint f x y hf) = gemPoint (fun i => d i - 1))
    (h : ∀ i, RelativeAction f x y hf (d i) (g ≫ gemProjection d i)
      (q ≫ gemProjection (fun i => d i - 1) i)) :
    ConnectingAction f x y hf d g hg q hq := by
  intro l a hl i
  obtain ⟨u, rfl⟩ := l.eq_homotopyClass
  have hu : u.map.app _ b2 = loopPoint y := by
    simpa using u.map_eq_of_mem b2 (Subcomplex.mem_ofSimplex_obj b2)
  rw [pushClass_mk, pushClass_mk, cyclicClassEquiv_mk,
    RelativeMorphism.ofSimplex₀_map, RelativeMorphism.ofSimplex₀_map, Category.assoc]
  exact RelativeAction.eval (h i) u.map hu (a i)
    (cyclicLoopClass_coordinate d y g hg u a hl i)

end HigherToposTheory.WielandTower
