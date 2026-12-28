module

public import HigherToposTheory.Chapter7.WielandComparisonData

/-!
# Strict comparison through a mapping path fiber

In the tower for HTT Warning 7.2.2.31, a pointed nullhomotopy of the
attachment on the original source lifts its comparison to the next stage.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.NextComparison

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The lift projects strictly to the original comparison, so every pointed
class detected by the comparison is also detected by the lift. -/
theorem lift_target {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) (z : Z _⦋0⦌) (j : PMap z x)
    (h : RelCylinder (.ofSimplex z) (j.map ≫ f) (SSet.const y)) :
    ∃ b : PMap z (fiberPoint f x y hf),
      b.map ≫ fiberProj f y (pathStart Y) (pathEnd Y) = j.map ∧
      ∀ n, Function.Surjective (pointPullLinear j n) →
        Function.Surjective (pointPullLinear b n) := by
  have hj : j.map.app _ z = x := by
    simpa using j.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z)
  have hr : Rel (.ofSimplex z) (j.map ≫ f) (SSet.const y) := by
    have e := h.agree
    obtain ⟨H, h₀, h₁, hA⟩ := h
    exact ⟨H, h₀, h₁, by rw [hA, e]⟩
  obtain ⟨b, hb, he⟩ := (rel_iff_exists_fiberLift f x y hf j.map z hj).mp hr
  let lift := RelativeMorphism.ofSimplex₀ b z _ hb
  let p := RelativeMorphism.ofSimplex₀ (fiberProj f y (pathStart Y) (pathEnd Y))
    (fiberPoint f x y hf) x (fiberProj_fiberPoint f x y hf)
  refine ⟨lift, he, ?_⟩
  intro n hjn a
  obtain ⟨c, rfl⟩ := hjn a
  refine ⟨pointPullLinear p n c, ?_⟩
  obtain ⟨g, rfl⟩ := c.eq_homotopyClass
  apply congrArg RelativeMorphism.homotopyClass
  exact RelativeMorphism.ext (congrArg (fun k => k ≫ g.map) he)

end HigherToposTheory.WielandTower.NextComparison
