module

import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroups

/-! Import test for the fibres of the homotopy groups of a space. -/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- If the simplicial homotopy group of `X` at `x` is trivial, then the fibre of `πₙ(X)` at `x` has
exactly one path component, namely the base point. -/
example {X : KanCat.{u}} {x : X.obj _⦋0⦌} {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t} (hb : IsSphereHomotopyGroup n k b)
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))
    (h : ∀ g : SimplicialHomotopyGroup X.obj n x, g = 1) :
    ∃ c, ∀ d, d = spacesπ₀.map
      (homMk ((b.map P.functor).map (simplicialOvercategoryProjection _))) c := by
  obtain ⟨-, -, -, E, -, -, -, hE⟩ := hb.exists_equiv_simplicialHomotopyGroup P
  obtain ⟨U⟩ := nonempty_unique_spacesπ₀_functor_id P
  refine ⟨U.default, fun d ↦ ?_⟩
  rw [hE, ← h (E.symm d), Equiv.apply_symm_apply]

example : List Lean.Name := [
  ``IsPullbackSquare.exists_isIso_comp_top,
  ``IsSphereHomotopyGroup.exists_pointedSphereMapSpace_comparison,
  ``equivPointedSphereMapSpace]
