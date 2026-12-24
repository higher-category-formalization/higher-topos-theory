module

import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupsDetermined

/-! Import test for the determined comparison of homotopy groups of a space. -/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- For every homotopy group `(t, b)` of `X`, the simplicial homotopy group at `x` is trivial if and
only if every point of the fibre of `t` at `x` is the base point. -/
example {X : KanCat.{u}} {x : X.obj _⦋0⦌} {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t} (hb : IsSphereHomotopyGroup n k b)
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)) :
    (∀ g : SimplicialHomotopyGroup X.obj n x, g = 1) ↔ ∀ c d, d = spacesπ₀.map
      (homMk ((b.map P.functor).map (simplicialOvercategoryProjection _))) c := by
  obtain ⟨σ, hσ, -, h⟩ := hb.exists_truncationEdge_equiv
  obtain ⟨U⟩ := nonempty_unique_spacesπ₀_functor_id P
  refine ⟨fun hg c d ↦ ?_, fun hd g ↦ (simplicialHomotopyGroupEquiv P hσ).injective ?_⟩
  · rw [← h x P c, ← hg ((simplicialHomotopyGroupEquiv P hσ).symm d), Equiv.apply_symm_apply]
  · rw [h x P U.default]
    exact hd _ _

example : List Lean.Name := [
  ``existsUnique_sphereFibreMap,
  ``existsUnique_equiv_simplicialHomotopyGroup,
  ``simplicialHomotopyGroupEquiv_naturality,
  ``existsUnique_comp_eq_of_isLocalizationMorphism]
