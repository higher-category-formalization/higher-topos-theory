module

public import HigherToposTheory.Chapter7.WielandFamilyRestriction
public import HigherToposTheory.Chapter7.WielandFiberCoordinate
public import HigherToposTheory.Chapter7.WielandRelativeDesuspension

/-!
# Restricting the mapping-fiber attachment to a relative family of loops

The correction used to make the attaching coordinate vanishes on the loop
inclusion. One choice of attaching map therefore works for all test families,
including those fixed along the three sides of another loop.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- The test of a single attaching coordinate on every relative family. -/
def RelativeAction (m : ℕ) (g : Y ⟶ EM m)
    (c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM (m - 1)) : Prop :=
  ∀ {Z : SSet.{0}} (A : Z.Subcomplex) (u : Z ⟶ loopFiber y),
    A.ι ≫ u = SSet.const (loopPoint y) →
    ∀ (b : Z ⟶ EM (m - 1)), A.ι ≫ b = emZero (m - 1) →
      RelativeDescent A m (u ▷ Δ[1] ≫ loopEval y ≫ g) b →
      RelCylinder A ((u ≫ loopInclusion f x y hf) ≫ c) b

/-- The corrected coordinate reads the prescribed relative representative. -/
theorem relativeAction_of_desuspends {m : ℕ} (g : Y ⟶ EM m)
    (c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM (m - 1))
    (hc : c.app _ (fiberPoint f x y hf) = zeroVertex (ZMod 2) (m - 1))
    (H : fiberOf f y (pathStart Y) (pathEnd Y) ⊗ Δ[1] ⟶ EM m)
    (hH : Desuspends (fiberPoint f x y hf) m H c)
    (hloop : loopInclusion f x y hf ▷ Δ[1] ≫ H = loopEval y ≫ g) :
    RelativeAction f x y hf m g c := by
  intro Z A u hu b hb hk
  apply hH.readRelative hc A _ (loopFamily_inclusion_zero f x y hf u A hu) b hb
  rw [comp_whiskerRight, Category.assoc, hloop]
  exact hk

/-- Choose the attaching map once, before the source, fixed subcomplex,
family of loops or proposed lower representatives are specified. -/
theorem exists_relative_attachment {ι : Type} (d : ι → ℕ) (g : Y ⟶ gem d)
    (hg : g.app _ y = gemPoint d)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint d))) :
    ∃ q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ gem (fun i => d i - 1),
      q.app _ (fiberPoint f x y hf) = gemPoint _ ∧
      ∀ i, RelativeAction f x y hf (d i) (g ≫ gemProjection d i)
        (q ≫ gemProjection _ i) := by
  choose c hc H hH hloop using exists_fiber_coordinates f x y hf d g hg h
  refine ⟨gemLift _ c, funext hc, fun i => ?_⟩
  rw [gemLift_projection]
  exact relativeAction_of_desuspends f x y hf _ _ (hc i) (H i) (hH i) (hloop i)

end HigherToposTheory.WielandTower
