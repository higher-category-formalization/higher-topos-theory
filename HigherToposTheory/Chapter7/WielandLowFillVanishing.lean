module

public import HigherToposTheory.Chapter7.WielandLowFillIntegrate
public import HigherToposTheory.Chapter7.WielandLowFillPrimitive
public import HigherToposTheory.Chapter7.WielandLowFillExact

/-!
# Pointed cohomology from low-dimensional boundary fillers

For the input to HTT Warning 7.2.2.31, a path to every vertex kills
reduced degree zero. Triangles make integration of an edge cocycle
along those paths into a primitive.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LowFill

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} (x : X _⦋0⦌)
  (h₁ : ∀ a : (∂Δ[1] : SSet.{0}) ⟶ X, ∃ b : Δ[1] ⟶ X, (boundary 1).ι ≫ b = a)
  (h₂ : ∀ a : (∂Δ[2] : SSet.{0}) ⟶ X, ∃ b : Δ[2] ⟶ X, (boundary 2).ι ≫ b = a)

include h₁ h₂ in
/-- The edge cocycle is the coboundary of its vertex potential. -/
theorem one_zero (a : PointH x 1) : a = 0 := by
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  obtain ⟨p, hp⟩ := potential x h₁ h₂ f.map
  obtain ⟨u, hu⟩ := exists_primitive p
  exact exact_zero x f.map (pointedMapEquiv x _ f).property u
    (emEval_ext fun e => (hu e).trans (hp e).symm)

include h₁ h₂ in
/-- All pointed classes below degree two vanish. -/
theorem below_two (k : ℕ) (hk : k < 2) : Subsingleton (PointH x k) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact zero_subsingleton x h₁
  · exact ⟨fun a b => (one_zero x h₁ h₂ a).trans (one_zero x h₁ h₂ b).symm⟩

end HigherToposTheory.WielandTower.LowFill
