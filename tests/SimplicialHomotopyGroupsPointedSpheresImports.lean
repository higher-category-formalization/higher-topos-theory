module

import HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres

/-! Import test for simplicial homotopy groups and pointed spheres. -/

open CategoryTheory HigherToposTheory Opposite SSet
open SimplicialHomotopyGroup
open scoped Simplicial

universe u

/-- If every map `∂Δ[n + 1] ⟶ X` is freely homotopic to a constant map, then `πₙ(X, x)` is
trivial. -/
example {X : SSet.{u}} [X.KanComplex] {n : ℕ} {x : X _⦋0⦌}
    (h : ∀ g : (∂Δ[n + 1] : SSet.{u}) ⟶ X, ∃ y, simplicialMapClass g =
      simplicialMapClass (SSet.const y)) (g : SimplicialHomotopyGroup X n x) : g = 1 := by
  apply (equivPointedSpheres X n x).injective
  obtain ⟨v, hv⟩ := π₀.mk_surjective (equivPointedSpheres X n x g)
  obtain ⟨y, hy⟩ := h ((functionSpaceVertexEquiv _ X).symm v.1)
  refine eq_equivPointedSpheres_one (y := y) (Eq.trans ?_ hy)
  rw [← hv]
  exact congrArg π₀.mk (Equiv.apply_symm_apply _ _).symm

example : List Lean.Name := [
  ``fibration_evalAtVertex, ``exists_pointedSphereMap, ``equivPointedSpheres_mk]
