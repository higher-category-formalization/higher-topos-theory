module

import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupNaturality

/-! Import test for the naturality of the homotopy groups of a space, HTT Remark 6.5.1.6. -/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- For every map `h` of Kan complexes some map of the fibres of the homotopy groups at `x` and `h
x` corresponds to the map of simplicial homotopy groups given by `h`, simultaneously for all `x`: it
comes from one morphism of the homotopy groups over `h`. -/
example {X Y : KanCat.{u}} (h : X ⟶ Y) {n : ℕ}
    {t : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {t' : (simplicialOvercategory
      (SSet.const (spaces.ofKan Y) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {σ : Edge (sphereVertex X n) t} {σ' : Edge (sphereVertex Y n) t'}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (hσ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge))
    (ht' : IsTruncatedObject 0 t') :
    ∃ ψ, ∀ (x : X.obj _⦋0⦌) P P' (g : SimplicialHomotopyGroup X.obj n x),
      simplicialHomotopyGroupEquiv P' hσ' (SimplicialHomotopyGroup.map h.hom _ rfl g) =
        fibreMap (h := h) rfl P P' ψ (simplicialHomotopyGroupEquiv P hσ g) := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_homotopyGroupMap (h := h) (σ' := σ') hσ ht'
  exact ⟨ψ, fun x P P' g ↦ simplicialHomotopyGroupEquiv_map rfl P P' ψ hσ hσ' hψ g⟩

example : List Lean.Name := [
  ``existsUnique_fibreMap,
  ``fibreMap_mul,
  ``homMk_spaceOverEdge_comp_spacesOverMapEdge,
  ``ArrowsOver.bijective_homMk_comp_ofTarget]
